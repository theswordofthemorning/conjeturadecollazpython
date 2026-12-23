import CodexBPesoNecesario

/- Codex B · Las posiciones impares se pueden ordenar en cualquier
   módulo impar sin alterar el resto de la suma. Se obtiene una cota
   uniforme para el último índice y para la suma construida. -/
namespace CodexBOrdenarImpares
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBSumasDeImpares (Forma)
attribute [local irreducible] Salidas.T iterar peso
variable {x z A B j i M k r N D : ℕ}
set_option maxHeartbeats 1500000

def Realiza (k A D : ℕ) :=
    ∀ N≥D, ∀ x z, 3^k*x+A=2^N*z → iterar N x=z ∧ peso N x=k

theorem vacia (d : ℕ) : Realiza 0 0 d := by
  intro N _ x z h
  rw [pow_zero,one_mul,add_zero] at h
  exact (CodexBTrazo.nulo N).mpr h

theorem agrega (t : Realiza k A D) (l : D ≤ i) : Realiza (k+1) (3*A+2^i) (i+1) := by
  intro N r x z e
  rw [show 3^(k+1)*x+(3*A+2^i)=3*(3^k*x+A)+2^i by rw [pow_succ];ring,
    show N = i+(N-i) by omega,pow_add 2,mul_assoc (2^i)] at e
  have d : 2^i∣3^k*x+A := by
    apply ((by decide : Nat.Coprime 2 3).pow_left i).dvd_of_dvd_mul_left
    exact (Nat.dvd_add_left (dvd_refl (2^i))).mp (e.symm ▸ dvd_mul_right _ _)
  obtain ⟨y,b⟩ := d
  obtain ⟨v,w⟩ := t i l x y b
  rw [b] at e
  have f : 3*y+2^0=2^(N-i)*z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i)
    rw [←e];ring
  obtain ⟨c,g⟩ := CodexBUnImparEnFechaFija.recorre f (by omega : 0<N-i)
  rw [show N = i+(N-i) by omega,sumar,Cota.sumaPeso,v,w,c,g]
  exact ⟨rfl,rfl⟩

theorem vuelta (c : Nat.Coprime 2 M) (i : ℕ) :
    2^(i%M.totient) ≡ 2^i [MOD M] := by
  have e := ((Nat.ModEq.pow_totient c).pow (i/M.totient)).mul_left (2^(i%M.totient))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at e
  exact e.symm

theorem ajusta (l : 0<M) (c : Nat.Coprime 2 M) (i D : ℕ) :
    ∃ j, D≤j ∧ j<D+M.totient ∧ 2^j ≡ 2^i [MOD M] := by
  let u := (i+M.totient-D%M.totient)%M.totient
  have b := Nat.totient_pos.mpr l
  have t : D%M.totient<M.totient := Nat.mod_lt _ b
  refine ⟨D+u,by omega,Nat.add_lt_add_left (Nat.mod_lt _ b) _,?_⟩
  have e : D+u ≡ i [MOD M.totient] := by
    apply ((Nat.mod_modEq D M.totient).symm.add (Nat.mod_modEq _ _)).trans
    rw [Nat.add_sub_of_le (by omega : D%M.totient ≤ i+M.totient)]
    exact Nat.add_mod_right _ _
  exact (vuelta c _).symm.trans (by rw [show (D+u)%M.totient = i%M.totient from e];exact vuelta c _)

theorem ordena (l : 0<M) (c : Nat.Coprime 2 M) (t : Forma k A) :
    ∃ B, B ≡ A [MOD M] ∧ B<3^k*2^(k*M.totient) ∧ Realiza k B (k*M.totient) := by
  induction t with
  | cero => exact ⟨0,Nat.ModEq.rfl,by simp,vacia _⟩
  | @paso k A h j ih =>
    obtain ⟨B,r,f,g⟩ := ih
    obtain ⟨i,u,v,q⟩ := ajusta l c j (k*M.totient)
    rw [Nat.succ_mul k M.totient]
    refine ⟨3*B+2^i,(r.mul_left 3).add q,?_,fun _ b=>agrega g u _ (v.trans_le b)⟩
    let Y := 3^k*2^(k*M.totient+M.totient)
    have o : 2^i<Y :=
      (Nat.pow_lt_pow_right (by decide) v).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
    have a : 2*B≤Y := by
      have s := Nat.mul_le_mul_left (3^k) (Nat.pow_le_pow_right (n:=2) (by decide)
        (show k*M.totient+1≤k*M.totient+M.totient by have := Nat.totient_pos.mpr l;omega))
      rw [pow_succ,←mul_assoc] at s
      unfold Y;omega
    rw [pow_succ',mul_assoc]
    change 3*B+2^i<3*Y
    omega

end CodexBOrdenarImpares
#print axioms CodexBOrdenarImpares.vacia
#print axioms CodexBOrdenarImpares.agrega
#print axioms CodexBOrdenarImpares.vuelta
#print axioms CodexBOrdenarImpares.ajusta
#print axioms CodexBOrdenarImpares.ordena
