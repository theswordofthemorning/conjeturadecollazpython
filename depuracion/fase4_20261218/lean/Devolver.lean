import CifrasVuelta

/- Operador de continuación hacia atrás. Los dos hijos pueden usar
   recuentos distintos, según la posición que ocupe el vecino. -/
namespace CifrasVuelta
open Letras
set_option exponentiation.threshold 400
set_option maxRecDepth 6000
variable {n j : ℕ} {u v : Letras.Vector}

def mezcla (j x y : ℕ) := altos j x + bajos j y

theorem combina (j x y w : ℕ) :
    lee (mezcla j x y) w = if j ≤ w then lee x w else lee y w := by
  have p : ∀ w, lee (altos j x) w + lee (bajos j y) w < base := by
    intro i
    have a : lee x i < base := Nat.mod_lt _ positiva
    have b : lee y i < base := Nat.mod_lt _ positiva
    rw [deja,corta]
    split_ifs <;> omega
  rw [mezcla,suma p,deja,corta]
  split_ifs <;> omega

def tomaCon (leer : ℕ → ℕ → ℕ) (v : Letras.Vector) (f : Ficha) :=
  if f.a then (if f.pide then leer v.p f.w else leer v.a f.w)
  else (if f.pide then leer v.q f.w else leer v.b f.w)

def acotadoCon (leer : ℕ → ℕ → ℕ) (n : ℕ) (v : Letras.Vector) := ∀ f, tomaCon leer v f ≤ 2^n

def toma := tomaCon lee
def acotado (n : ℕ) (v : Letras.Vector) := ∀ f, toma v f ≤ 2^n

def volver (j : ℕ) (u v : Letras.Vector) : Letras.Vector :=
  let c := umbral j + 1
  let p := v.b / base
  let q := altos (umbral (j+1)) u.p + v.q / base
  ⟨altos c u.b + p, p, mezcla c (u.a + p) q, q⟩

theorem suma_dos {x y : ℕ} (hn : n < 373) (p : ∀ w, lee x w ≤ 2^n)
    (q : ∀ w, lee y w ≤ 2^n) :
    ∀ w, lee (x+y) w = lee x w + lee y w := by
  apply suma
  intro i
  exact (Nat.add_le_add (p i) (q i)).trans_lt (by
    rw [←mul_two,←pow_succ,base]
    exact Nat.pow_lt_pow_right (by decide) (by omega))

def punto (j : ℕ) (U V : Ficha → ℕ) (f : Ficha) :=
  let w := f.w
  let i := V ⟨w+1,false,false⟩
  let q := (if umbral (j+1) ≤ w then U ⟨w,true,true⟩ else 0) + V ⟨w+1,false,true⟩
  if f.a then
    if f.pide then i
    else (if umbral j + 1 ≤ w then U ⟨w,false,false⟩ else 0) + i
  else if f.pide then q
  else if umbral j + 1 ≤ w then U ⟨w,true,false⟩ + i else q

theorem suelta (j : ℕ) (U V : Ficha → ℕ) (f : Ficha) :
    punto j U V f = valor U (paso j f false) + valor V (paso j f true) := by
  have h := salto_umbral j
  obtain ⟨w,r,s⟩ := f
  by_cases x : w ≤ umbral j
  · have y : ¬ umbral j + 1 ≤ w := by omega
    by_cases z : w < umbral (j+1)
    · have t : ¬ umbral (j+1) ≤ w := by omega
      cases r <;> cases s <;> simp [punto,paso,exige,mueve,valor,x,y,z,t]
    · have t : umbral (j+1) ≤ w := by omega
      cases r <;> cases s <;> simp [punto,paso,exige,mueve,valor,x,y,z,t]
  · have y : umbral j + 1 ≤ w := by omega
    have z : ¬ w < umbral (j+1) := by omega
    have t : umbral (j+1) ≤ w := by omega
    cases r <;> cases s <;> simp [punto,paso,exige,mueve,valor,x,y,z,t]

theorem con_lectura (leer : ℕ → ℕ → ℕ)
    (inclinar : ∀ x w, leer (x/base) w = leer x (w+1))
    (dejar : ∀ c x w, leer (altos c x) w = if c ≤ w then leer x w else 0)
    (combinar : ∀ c x y w, leer (mezcla c x y) w = if c ≤ w then leer x w else leer y w)
    (unir : ∀ {x y : ℕ}, n < 373 → (∀ w, leer x w ≤ 2^n) →
      (∀ w, leer y w ≤ 2^n) → ∀ w, leer (x+y) w = leer x w + leer y w)
    (hn : n < 373) (hu : acotadoCon leer n u) (hv : acotadoCon leer n v)
    (j : ℕ) (f : Ficha) :
    tomaCon leer (volver j u v) f =
      valor (tomaCon leer u) (paso j f false) + valor (tomaCon leer v) (paso j f true) := by
  have l (w : ℕ) : leer (v.b / base) w ≤ 2^n := by
    rw [inclinar]
    exact hv ⟨w+1,false,false⟩
  have a := unir (x:=altos (umbral j+1) u.b) hn (fun w => by
    rw [dejar]
    split
    · exact hu ⟨w,false,false⟩
    · exact Nat.zero_le _) l
  have b := unir (x:=u.a) hn (fun w => hu ⟨w,true,false⟩) l
  have q := unir (x:=altos (umbral (j+1)) u.p) (y:=v.q/base) hn
    (fun w => by
      rw [dejar]
      split
      · exact hu ⟨w,true,true⟩
      · exact Nat.zero_le _) (fun w => by rw [inclinar]; exact hv ⟨w+1,false,true⟩)
  rw [←suelta]
  obtain ⟨w,r,s⟩ := f
  cases r <;> cases s
  · change leer (mezcla (umbral j+1) (u.a+v.b/base)
      (altos (umbral (j+1)) u.p + v.q / base)) w =
      if umbral j + 1 ≤ w then leer u.a w + leer v.b (w+1)
      else (if umbral (j+1) ≤ w then leer u.p w else 0) + leer v.q (w+1)
    rw [combinar,b,q,inclinar,inclinar,dejar]
  · change leer (altos (umbral (j+1)) u.p + v.q / base) w =
      (if umbral (j+1) ≤ w then leer u.p w else 0) + leer v.q (w+1)
    rw [q,dejar,inclinar]
  · change leer (altos (umbral j+1) u.b + v.b/base) w =
      (if umbral j + 1 ≤ w then leer u.b w else 0) + leer v.b (w+1)
    rw [a,dejar,inclinar]
  · exact inclinar _ _

theorem recurre (hn : n < 373) (hu : acotado n u) (hv : acotado n v)
    (j : ℕ) (f : Ficha) :
    toma (volver j u v) f =
      valor (toma u) (paso j f false) + valor (toma v) (paso j f true) :=
  con_lectura lee subir deja combina (fun h p q => suma_dos h p q) hn hu hv j f

theorem valor_acotado (h : acotado n v) (f : Option Ficha) :
    valor (toma v) f ≤ 2^n := by
  cases f with
  | none => exact Nat.zero_le _
  | some f => exact h f

theorem mantiene (hn : n < 373) (hu : acotado n u) (hv : acotado n v)
    (j : ℕ) : acotado (n+1) (volver j u v) := by
  intro f
  rw [recurre hn hu hv,pow_succ,mul_two]
  exact Nat.add_le_add (valor_acotado hu _) (valor_acotado hv _)

#print axioms recurre
#print axioms mantiene
end CifrasVuelta
