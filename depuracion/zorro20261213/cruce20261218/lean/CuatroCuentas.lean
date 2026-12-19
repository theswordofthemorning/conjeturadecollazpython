import Renglones

/-! Cada fila separa los dos restos y la obligación de elegir derecha.
    A y B son las dos opciones libres, P y Q las que arrastran esa obligación. -/
namespace Letras

def A (f : Ficha) := f.a && !f.pide
def P (f : Ficha) := f.a && f.pide
def B (f : Ficha) := !f.a && !f.pide
def Q (f : Ficha) := !f.a && f.pide
def espera (j : ℕ) (f : Ficha) := !f.a && exige j f
def libres (Z : Ficha → Bool) (j : ℕ) := desde Z (umbral j + 1)

set_option maxHeartbeats 1500000 in
theorem cuatro (j x : ℕ) :
    (reparte j (pesos x A) = pesos x (libres B j)) ∧
    (reparte j (pesos x P) = pesos x (desde (espera j) (umbral (j+1)))) ∧
    (reparte j (pesos x B) = fun f => pesos x (libres A j) f +
        x * (pesos x A f + pesos x P f + pesos x (libres B j) f)) ∧
    (reparte j (pesos x Q) = fun f => x * pesos x (espera j) f) ∧
    (pesos x (espera j) = fun f => pesos x Q f + pesos x (hasta B (umbral j+1)) f) := by
  have H (f : Ficha) :
      (reparte j (pesos x A) f = pesos x (libres B j) f) ∧
      (reparte j (pesos x P) f = pesos x (desde (espera j) (umbral (j+1))) f) ∧
      (reparte j (pesos x B) f = pesos x (libres A j) f +
          x * (pesos x A f + pesos x P f + pesos x (libres B j) f)) ∧
      (reparte j (pesos x Q) f = x * pesos x (espera j) f) ∧
      (pesos x (espera j) f = pesos x Q f + pesos x (hasta B (umbral j+1)) f) := by
    obtain ⟨w,a,e⟩ := f
    have t := salto_umbral j
    cases a <;> cases e <;> by_cases s : w ≤ umbral j <;> by_cases v : w < umbral (j+1)
    all_goals first | omega | skip
    all_goals
      simp [reparte,paso,exige,mueve,valor,pesos,desde,hasta,A,B,P,Q,espera,libres,
        s,v,show (umbral (j+1) ≤ w) = (¬ w < umbral (j+1)) by simp, pow_succ',
        show (umbral j < w) = (¬ w ≤ umbral j) by simp]
  exact ⟨funext fun f => (H f).1, funext fun f => (H f).2.1,
    funext fun f => (H f).2.2.1, funext fun f => (H f).2.2.2.1,
    funext fun f => (H f).2.2.2.2⟩

theorem suma_cuatro (x : ℕ) :
    (fun f : Ficha => x^f.w) = fun f => pesos x A f + pesos x P f + pesos x B f + pesos x Q f := by
  funext ⟨w,a,e⟩
  cases a <;> cases e <;> simp [pesos,A,P,B,Q]

structure Vector where
  a : ℕ
  p : ℕ
  b : ℕ
  q : ℕ
deriving DecidableEq

def vector (n x : ℕ) : Vector :=
  ⟨masa n (pesos x A),masa n (pesos x P),masa n (pesos x B),masa n (pesos x Q)⟩

def mover (x j : ℕ) (v : Vector) : Vector :=
  let l := guarda x (umbral j + 1) v.a
  let m := guarda x (umbral j + 1) v.b
  let d := v.q + (v.b-m)
  ⟨m, guarda x (umbral (j+1)) d, l + x*(v.a+v.p+m), x*d⟩

theorem transferir {n x : ℕ} (h : 6800 * 2^n < x) :
    vector (n+1) x = mover x (16+n) (vector n x) := by
  obtain ⟨a,p,b,q,l⟩ := cuatro (16+n) x
  simp only [vector,mover,sucesor,a,p,b,q,libres,agregar,escalar]
  rw [cortar _ _ h,cortar _ _ h,l,agregar,quitar _ _ h,cortar _ _ h]

#print axioms cuatro
#print axioms suma_cuatro
#print axioms transferir
end Letras
