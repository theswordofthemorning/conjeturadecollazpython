import CodexBAvocetasCuantasEscalas

/- Codex B · R704 · Avocetas. Fijado el desplazamiento, un resto binario admite a lo sumo una entrada de cada reunión. No se presupone ningún límite sobre su órbita. -/
namespace CodexBAvocetasUnaEntradaPorResto
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasPalabrasCargadas (Cargada posibles)
open CodexBAvocetasDesfase (necesaria)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x y X Y a b n p q z Q : ℕ}

theorem resto (n x : ℕ) :
    iterar n x=iterar n (x%2^n)+3^peso n (x%2^n)*(x/2^n) ∧ peso n x=peso n (x%2^n) := by
  have g := alzar n (x%2^n) (x/2^n)
  rwa [Nat.mod_add_div] at g

theorem crece (e : X+a*x+b*y=X+a*y+b*x) (t : a≠b) : x=y := by
  have f : (a:ℤ)*x+b*y=(a:ℤ)*y+b*x := by exact_mod_cast (by omega : a*x+b*y=a*y+b*x)
  have g : ((a:ℤ)-b)*(x-y)=0 := by linear_combination f
  rcases mul_eq_zero.mp g with u|u <;> omega

theorem unica (g : 0<n) (v : x%2^n=y%2^n) (e : iterar n x+y=iterar n y+x) :
    x=y := by
  have l : 3^peso n (y%2^n)≠2^n := by
    intro h
    have t := (show Odd (3:ℕ) by decide).pow (n:=peso n (y%2^n))
    rw [h,Nat.odd_iff] at t
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n from g)
    rw [pow_add,pow_one] at t
    omega
  rw [(resto n x).1,(resto n y).1,v] at e
  have a := Nat.mod_add_div x (2^n)
  have b := Nat.mod_add_div y (2^n)
  have t := crece (X:=iterar n (y%2^n)) (x:=x/2^n) (y:=y/2^n) (by omega) l
  rw [v,t] at a
  omega

theorem entrada (g : 0<n) (v : (x+Q*p)%2^n=(y+Q*p)%2^n)
    (e : iterar n (x+Q*p)=x+Q*q) (f : iterar n (y+Q*p)=y+Q*q) : x=y := by
  have a := unica g v (by rw [e,f];omega)
  omega

theorem admisible (a : p≤3) (b : 2≤q) (t : 2^n≤2*Q)
    (e : iterar n (z+Q*p)=z+Q*q) :
    (z+Q*p)%2^n∈posibles n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  unfold Cargada
  rw [←(resto ..).2]
  exact necesaria a b t e

end CodexBAvocetasUnaEntradaPorResto
#print axioms CodexBAvocetasUnaEntradaPorResto.resto
#print axioms CodexBAvocetasUnaEntradaPorResto.crece
#print axioms CodexBAvocetasUnaEntradaPorResto.unica
#print axioms CodexBAvocetasUnaEntradaPorResto.entrada
#print axioms CodexBAvocetasUnaEntradaPorResto.admisible
