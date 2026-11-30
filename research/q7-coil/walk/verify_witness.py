from pathlib import Path

def verify(word, dim):
    vertices = []
    v = 0
    for x in map(int, word):
        assert 0 <= x < dim
        vertices.append(v)
        v ^= 1 << x
    assert v == 0
    assert len(set(vertices)) == len(vertices)
    for i, a in enumerate(vertices):
        for j, b in enumerate(vertices):
            edge = (a ^ b).bit_count() == 1
            assert edge == ((i - j) % len(vertices) in {1, len(vertices) - 1})
    return len(vertices)

for log, dim in [('q6-26.log', 6), ('two-q6-26.log', 6), ('q7-positive48.log', 7)]:
    word = Path(log).read_text().splitlines()[0].split()[-1]
    print(log, verify(word, dim))
