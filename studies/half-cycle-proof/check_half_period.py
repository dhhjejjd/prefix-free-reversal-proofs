"""Reconstruct the smallest half-period witness and compare every missing mask."""
from collections import deque


def check(length=10):
    half = length // 2
    assert length >= 10 and length % 2 == 0 and length % 3 != 0
    u, z, v, final, dead = (length + i for i in (0, 3, 5, 6, 7))
    rotation = [*range(1, length), 0, u+1, u+2, u, z+1, z, v, dead, dead]
    gate = list(range(dead+1))
    for row, target in zip((0, 1, 2, 4, half, u, u+1, u+2, z, z+1, v, final),
                           (final, u, u+1, u+2, v, 1, 1, 2, 0, 4, half, dead)):
        gate[row] = target
    seed = 1 << final
    reached = {seed}
    queue = deque([seed])
    while queue:
        mask = queue.popleft()
        for letter in (rotation, gate):
            nxt = sum(((mask >> target) & 1) << row for row, target in enumerate(letter))
            if nxt not in reached:
                reached.add(nxt)
                queue.append(nxt)
    long_mask = (1 << length) - 1
    full = (1 << final) - 1
    missing = {x for x in range(full+1) if x not in reached}
    predicted = {long_mask | (x << length) for x in range(64)}
    for i in range(length):
        predicted.add(full ^ (1 << i))
        predicted.add(full ^ (1 << i) ^ (1 << ((i+half) % length)))
    assert missing == predicted
    print(f"L={length}, source states={dead+1}, R={len(reached)}, M={len(missing)}")


if __name__ == "__main__":
    check()
