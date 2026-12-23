import CodexBDemoraEntreDosPadres

/- Codex B · Si se fijan los 16 unos iniciales y cualquier
   progresión impar del índice, la primera subida puede tener
   cualquier longitud a partir de 16. Se conserva tras refinar. -/
namespace CodexBSubidasPrescritas
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBPrimerAscenso (Pico sube)
open CodexBCartografia (anota marca)
open CodexBTodosLosResiduos (universal)
attribute [local irreducible] T iterar peso
variable {a b x y M q m n z s h : ℕ}
set_option maxHeartbeats 1800000

theorem pico (t : 0<m) (e : x+1 ≡ 2^m [MOD 2^(m+1)]) : Pico x m := by
  have p : 1<2^m := Nat.one_lt_pow t.ne' (by decide)
  have g : 2^m<2^(m+1) := by rw [pow_succ];omega
  rw [Nat.ModEq,Nat.mod_eq_of_lt g] at e
  have l := Nat.mod_add_div (x+1) (2^(m+1))
  rw [e,pow_succ,mul_assoc,←mul_one (2^m)] at l
  let c := (x+1)/2^(m+1)
  have u : x+1=2^m*(1+2*c) := by
    unfold c
    rw [mul_add,pow_succ 2 m]
    simpa only [mul_one] using l.symm
  exact (sube u (by omega) (by rw [mul_one] at l;omega)).1

theorem prepara (t : 16≤m) (o : Nat.Coprime 2 q) (d : 2^16∣a+1) :
    ∃ b, b ≡ a [MOD 2^16*q] ∧ b+1 ≡ 2^m [MOD 2^(m+1)] := by
  obtain ⟨c,r⟩ := d
  obtain ⟨v,_,e⟩ := CodexBDosOrdenesUnPeso.fija (by positivity : 0<2^(m-16+1))
    (o.symm.pow_right _) c (2^(m-16))
  refine ⟨a+2^16*q*v,Nat.add_mul_mod_self_left _ _ _,?_⟩
  have p := e.mul_left' (2^16)
  rw [←pow_add,←pow_add,show 16+(m-16+1)=m+1 by omega,show 16+(m-16)=m by omega,
    mul_add,←r] at p
  rwa [show a+2^16*q*v+1=2^16*(q*v)+(a+1) by ring]

theorem pareja (l : 0<M) (a b : ℕ) :
    ∃ k, ∀ K≥k, ∃ n, ∀ N≥n, ∀ z, z%3≠0 →
      ∃ x y, x ≡ a [MOD M] ∧ y ≡ b [MOD M] ∧ y<x ∧
      iterar (N+1) x=z ∧ iterar N y=z ∧ peso (N+1) x=K ∧ peso N y=K ∧
      anota x (N+1) y N (1,0) := by
  obtain ⟨k,u⟩ := universal l
  refine ⟨k,fun K h=>?_⟩
  obtain ⟨n,t⟩ := u K h
  refine ⟨n,fun N w z e=>?_⟩
  obtain ⟨R,f,g⟩ := t N w
  have c : (2*z)%3≠0 := by omega
  obtain ⟨x₁,x₂,x₃⟩ := f _ (Nat.mod_lt a l) _ c
  obtain ⟨y₁,y₂,y₃⟩ := f _ (Nat.mod_lt b l) _ e
  have r := g _ (Nat.mod_lt b l) _ (Nat.mod_lt a l) _ _ e c (by omega)
  have t₁ : iterar (N+1) (R (a%M) (2*z))=z := by
    rw [CodexBVisita.paso,x₂,T];split <;> omega
  have t₂ : peso (N+1) (R (a%M) (2*z))=K := by
    rw [Cota.sumaPeso,x₂,x₃,peso,peso];omega
  refine ⟨_,_,x₁,y₁,r,t₁,y₂,t₂,y₃,t₁.trans y₂.symm,?_⟩
  ext <;> simp [marca,t₂,y₃]

end CodexBSubidasPrescritas
#print axioms CodexBSubidasPrescritas.pico
#print axioms CodexBSubidasPrescritas.prepara
#print axioms CodexBSubidasPrescritas.pareja
