import CodexBPrecioInverso

/- Codex B · Control por extremos del coste par mínimo. Los códigos e
   representan b=e−15 para evitar restas truncadas. Se comprueban TODOS
   los orígenes al último corte de cada tramo y uno en el primero. -/
namespace CodexBCotasCadena
open Salidas Reinicios CodexBTrazo

def coste (r j : ℕ) : ℕ :=
  if r%9=1 then 2 else
  if r%9=3 then 3 else
  if r%9=7 then (if j=0 then 4 else 3) else
  if r%9=6 then (if (r+1)%2^(j-1)=0 then 5 else 2) else
  if (r=51327 ∧ 15≤j) ∨ (r=125055 ∧ 16≤j) then 2 else
  if (r+1)%2^(j-1)=0 then 4 else 3

def codigo (r j c : ℕ) : ℕ :=
  if c=2 then (if r%9=1 then 8 else if r%9=6 then 18 else 6) else
  if c=3 then (if r%9=0 then 24 else if r%9=3 then 18 else 16) else
  if c=4 then (if j=0 ∧ r%9=7 then 8 else 24) else 48

def codigos (c : ℕ) : List ℕ :=
  if c=2 then [6,8,18] else if c=3 then [0,16,18,24,34,70,78] else
  if c=4 then [8,24] else [48]

def acepta (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,p,z => p != 0 || f z
  | d+1,p,z =>
    if p=0 then f (2^(d+1)*z) else
    if z%3=0 then true else
    (decide (d<p) || acepta f d p (2*z)) &&
    (z%3 != 2 || acepta f d (p-1) ((2*z-1)/3))

def banda (r c u : ℕ) : Bool :=
  (codigos c).any fun e=>9*u+15 == 2^(c+2)*r+e

def extremo (r j c : ℕ) : Bool :=
  acepta (banda r c) (j+c+2) (peso j r+2) (iterar j r)

def candidato (r j c : ℕ) : ℕ := (2^(c+2)*r + codigo r j c - 15)/9

def existe (r j c : ℕ) : Bool :=
  decide (Trazo (j+c+2) (peso j r+2) (candidato r j c) (iterar j r))

def fecha (r j : ℕ) : Bool :=
  let c := coste r j
  ((j != 16 && c == coste r (j+1)) || extremo r j c) &&
  ((j == 0 && r%3 == 0) || (decide (1<j) && c == coste r (j-1)) || existe r j c)

def fila (r : ℕ) : Bool := decide (27≤r) && (List.range 17).all (fecha r)
end CodexBCotasCadena
#print axioms CodexBCotasCadena.fila
