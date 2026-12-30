import Mathlib

namespace LieCharTwo.PlaneData

abbrev I := Fin 26
abbrev M := Fin 16

/-- Each column is a 5-bit code. Values 26 and 27 mean zero and h+t. -/
def entry (w : ℕ) (j : I) := (w >>> (5*j.val)) % 32

-- BEGIN DATA
def rows : I → ℕ :=
  ![0x338bdab49ca307b9ac5ab5ad6b5ad6b5a,
    0x358beb549eb507eb4c5e928398a418b5a,
    0x2f6d6a72d69eed696ad6b5ad6b5a0685a,
    0x35ace35aad35a8c35a6b35ad6b5ad007a,
    0x355d4f59d5d9a56a1a7681ad6b5ad689a,
    0x351d3d9a56b59d5e9a96b40d6b5ad68ba,
    0x19a56b51d3f55d4f1ab6b5a06b5ad68da,
    0x34dd2e1a76a9a96b59d5f5ad035ad68fa,
    0x21a76b4dd2f1ab6b55d4f5ad681ad691a,
    0x29a96b1ab6b4dd2f51d3f5ad6b40d693a,
    0x346d6b45d6b44d683a169f3beb5a66b4a,
    0xfad691ad693ad6b5bd0b5ad5a4e6e96b,
    0x35ad1b5ad175ad107adea35ceb5ad298c,
    0x35a3eb5a46b5a4eb43d075ad6290d2f4d,
    0x348d6b47d683a16b44d697ad4efa86b4e,
    0xbad68dad6b5bd093ad6b5696b4a8e9ef,
    0x35ad235ad1c7adeb5ad11bad573ad3a10,
    0x35a2eb5a36b43d075a4eb58a6b4cd3f51,
    0x349d683a16b47d6b45d6b4bd3f57a6b52,
    0x9ad6b5bd08dad691ad6ada7695aaea73,
    0x35ad247adeb5ad1f5ad174dd4759d4a94,
    0x35a26b43d075a36b5a46b1a8699ad4f55,
    0x3a16b49d6b48d6b46d6b5a5e9f3c6b56,
    0x35bd089ad68bad68fad6a4ed2b5aceaf7,
    0x7adeb5ad275ad235ad1b5a6ea35d5b18,
    0x343d075a26b5a2eb5a3ea90d335ad5f59]

def linear : M → ℕ :=
  ![0x2f6d6a72d69eed696ad6b5ad6b5a0685a,
    0x35ace35aad35a8c35a6b35ad6b5ad007a,
    0x346d6b45d6b44d683a169f3beb5a66b4a,
    0xfad691ad693ad6b5bd0b5ad5a4e6e96b,
    0x348d6b47d683a16b44d697ad4efa86b4e,
    0xbad68dad6b5bd093ad6b5696b4a8e9ef,
    0x349d683a16b47d6b45d6b4bd3f57a6b52,
    0x9ad6b5bd08dad691ad6ada7695aaea73,
    0x3a16b49d6b48d6b46d6b5a5e9f3c6b56,
    0x35bd089ad68bad68fad6a4ed2b5aceaf7,
    0x353d6b57d695ad69dad685ad6b5a26b5a,
    0x34fd695ad6b57d6a5ad6b42d6b5a2eb5a,
    0x15ad6b4fd6b53d6adad6b5a16b5a36b5a,
    0x34bd69dad6a5ad6b57d6b5ad0b5a3eb5a,
    0x1dad6b4bd6adad6b53d6b5ad685a46b5a,
    0x25ad6adad6b4bd6b4fd6b5ad6b424eb5a]

def quadratic : M → ℕ :=
  ![0x35ad6b5ad6b5ad6b5ad6b5ad6b5a16b5a,
    0x35ad6b5ad6b5ad6b5ad6b5ad6b5ad0f5a,
    0x35ad6b5ad6b5ad695ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b5ad6b4bd6b5ad6b5ad6b5a,
    0x35ad6b5ad69dad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b4fd6b5ad6b5ad6b5ad6b5a,
    0x35ad6a5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b53d6b5ad6b5ad6b5ad6b5ad6b5a,
    0x2dad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x357d6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a,
    0x35ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a]

def axes : Fin 3 → Fin 8 → I :=
  ![![2, 3, 4, 5, 6, 7, 8, 9],
    ![10, 13, 14, 17, 18, 21, 22, 25],
    ![11, 12, 15, 16, 19, 20, 23, 24]]

def dual : I → I := ![1, 0, 3, 2, 9, 8, 7, 6, 5, 4, 13, 12, 11, 10, 17, 16, 15, 14, 21, 20, 19, 18, 25, 24, 23, 22]
-- END DATA

def br (i : I) := entry (rows i)
def D (i : M) := entry (linear i)
def R (i : M) := entry (quadratic i)

def mask (a : ℕ) := if a = 26 then 0 else if a = 27 then 3 else 2^(a%26)

def run (a : ℕ) (f : I → ℕ) : ℕ :=
  if a = 26 then 0 else if a = 27 then f 0 ^^^ f 1 else f (Fin.ofNat 26 a)

def mul (a b : ℕ) := run a fun i => run b fun j => mask (br i j)

def nested (i j l : I) := run (br j l) (fun u => mask (br i u))

def cyc (i j l : I) := nested i j l ^^^ (nested j l i ^^^ nested l i j)

def tor (i : I) : ℕ := if i.val < 2 then i.val else 26

def axis (j : Fin 3) : ℕ := if j = 0 then 0 else if j = 1 then 1 else 27

def ht (j : Fin 3) (i : Fin 2) : Bool := decide (j.val ≠ i.val)

end LieCharTwo.PlaneData
