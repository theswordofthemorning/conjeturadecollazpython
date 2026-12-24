import CodexBAvocetasSemillasParaLosCuatroPrefijos

/- Codex B · R781 · Avocetas. Con a impares en n pasos, el resto aumenta como máximo hasta 2^(n-a) por (3^a−2^a). Se alcanza poniendo primero todos los pares. -/
namespace CodexBAvocetasElIntervaloDeUnaPalabra
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasRestosDeUnaRecta (resto)
open CodexBAvocetasLaConstanteDeUnaPalabra (suma)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def cima (n a : ℕ) : ℤ := 2^(n-a)*3^a-2^n
variable {n x : ℕ}

theorem tope (n x : ℕ) : resto n x≤cima n (peso n x) := by
  induction n generalizing x with
  | zero => simp [resto,cima,peso,iterar]
  | succ n ih =>
    have l := pocos n (T x)
    have t := ih (T x)
    unfold cima at t ⊢
    rw [suma,peso]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [e,zero_add,Nat.cast_zero,mul_zero,add_zero,
        show n+1-peso n (T x)=n-peso n (T x)+1 by omega,pow_succ,pow_succ]
      linear_combination 2*t
    rw [e,add_comm 1,Nat.cast_one,mul_one,Nat.add_sub_add_right,
      pow_succ 3,pow_succ 2 n]
    have h : (3:ℤ)^peso n (T x)≤2^(n-peso n (T x))*3^peso n (T x) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))
    linear_combination 2*t+h

theorem impares (f : peso n x=n) : resto n x=3^n-2^n := by
  induction n generalizing x with
  | zero => simp [resto,iterar,peso]
  | succ n ih =>
    rw [peso] at f
    have := pocos n (T x)
    have u : peso n (T x)=n := by omega
    rw [suma,ih u,u,show x%2=1 by omega,Nat.cast_one,pow_succ,pow_succ]
    ring

theorem alcanza (a b : ℕ) : ∃ x, peso (a+b) x=a ∧ resto (a+b) x=cima (a+b) a := by
  let y := 2^a-1
  have h : peso a y=a := CodexBAvocetasUnaColumnaDePesoAlto.unos
    (by unfold y;rw [Nat.sub_add_cancel (one_le_pow₀ (by decide : 1≤(2:ℕ)))])
  obtain ⟨e,t⟩ := CodexBAvocetasCuatroPorImpar.ceros b y
  refine ⟨2^b*y,?_,?_⟩
  · rw [add_comm,Cota.sumaPeso,t,e,h,zero_add]
  have u := impares h
  rw [resto,cima,add_comm a b,Cota.sumaPeso,t,e,h,zero_add,Salidas.sumar,e,
    Nat.add_sub_cancel,pow_add]
  unfold resto at u
  rw [h] at u
  push_cast
  linear_combination (2:ℤ)^b*u

end CodexBAvocetasElIntervaloDeUnaPalabra
#print axioms CodexBAvocetasElIntervaloDeUnaPalabra.tope
#print axioms CodexBAvocetasElIntervaloDeUnaPalabra.impares
#print axioms CodexBAvocetasElIntervaloDeUnaPalabra.alcanza
