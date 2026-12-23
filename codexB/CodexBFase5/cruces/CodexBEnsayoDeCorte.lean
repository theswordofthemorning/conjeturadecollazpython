import CodexBTablaDeCortes

/- Codex B · Dos controles finitos para los tramos que aún
   no han alcanzado el corte de siete tritos. -/
namespace CodexBEnsayoDeCorte
open Salidas (T iterar)
open Reinicios (peso)
open CodexBTablaDeCortes

def permite (x : ℕ) := x%2=1 ∨ marca (x%2187)=true

def completo (z m : ℕ) :=
  if m%2187=0 then marca (z%2187)
  else decide (m*(2187/m)=2187) &&
    (List.range (2187/m)).all (fun i=>marca ((z+m*i)%2187))

def prueba (z m : ℕ) := decide (z%2=1) || completo z m

def prefijo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,z,m,_ => completo z m
  | d+1,z,m,b =>
    let rama := fun v=>
      let a := m*3^(v%2)
      if 2*b<a then prueba v m && prefijo d (T v) a (2*b) else true
    rama z && rama (z+m)

def tramo (q i : ℕ) :=
  let z := iterar i q
  let m := 3^peso i q
  if i<12 then prueba z m else completo z m

def puerta (q : ℕ) := (List.range 13).all (fun i=>decide (i=0) || tramo q i)

def par (r : ℕ) := (1094*r)%2187
def impar (r : ℕ) := (1094*(3*r+1))%2187

def localiza (r : ℕ) := decide (1000≤valor r ∧ valor r≤7020 ∧
    25*(valor (impar r)+(if marca r then valor (par r) else 0))≤47*valor r)

end CodexBEnsayoDeCorte
#print axioms CodexBEnsayoDeCorte.prefijo
#print axioms CodexBEnsayoDeCorte.puerta
#print axioms CodexBEnsayoDeCorte.localiza
