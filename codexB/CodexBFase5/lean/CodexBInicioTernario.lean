import CodexBTroncoPar
import CodexBPasoTernario

/- Codex B · Al fijar el reloj de una entrada con un solo paso impar
   todavía se pueden prescribir tantos tritos iniciales como se quiera.
   La cota del reloj es uniforme en el destino primo con tres. -/
namespace CodexBInicioTernario
open Salidas Reinicios CodexBDosEntradas CodexBTroncoPar CodexBPasoTernario Finset
variable {a K x d j y : ℕ}

theorem uniforme (n K : ℕ) :
    ∃ B, ∀ r, r%3≠0 → ∃ i, n≤ i ∧ i<B ∧ 2^i ≡ r [MOD 3^(K+1)] := by
  let M := 3^(K+1)
  have f (r : ℕ) (u : r%3≠0) : ∃ i, n≤ i ∧ 2^i ≡ r [MOD M] := by
    obtain ⟨i,v,t,w⟩ := ajusta u (by decide : 1%3≠0) n (K+1)
    rw [mul_one] at w
    exact ⟨i,t,by rw [w];simp [Nat.ModEq,M]⟩
  choose! g q using f
  refine ⟨(range M).sup g+1,?_⟩
  intro r v
  have m : 0<M := by unfold M;positivity
  have u : (r%M)%3≠0 := by rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : K+1≠0))]
  have t := q (r%M) u
  exact ⟨g (r%M),t.1,Nat.lt_succ_of_le (le_sup (mem_range.mpr (Nat.mod_lt _ m))),
    t.2.trans (Nat.mod_modEq _ _)⟩

theorem seleccion (a K : ℕ) :
    ∃ B, ∀ x d, x%3≠0 → B≤d →
      ∃ i, a+2≤ i ∧ i<d ∧ 2^i+3*a ≡ 2^d*x [MOD 3^(K+1)] := by
  obtain ⟨B,f⟩ := uniforme (a+2) K
  refine ⟨B,?_⟩
  intro x d h l
  let r := 2^d*x+3^(K+1)*a-3*a
  have p : 3*a≤2^d*x+3^(K+1)*a :=
    le_trans (Nat.mul_le_mul_right _ (by simpa only [pow_one] using Nat.pow_le_pow_right (show 0<3 by decide) (show 1≤K+1 by omega))) (Nat.le_add_left _ _)
  have e : r+3*a=2^d*x+3^(K+1)*a := Nat.sub_add_cancel p
  have t := unidad x h d
  have g : r%3≠0 := by rw [pow_succ,mul_comm _ 3,mul_assoc] at e;omega
  obtain ⟨i,m,v,w⟩ := f _ g
  exact ⟨i,m,v.trans_le l,(w.add_right _).trans (by rw [e];simp [Nat.ModEq])⟩

theorem un_impar (u : x%3≠0) (m : a+2≤j) (l : j<d)
    (w : 2^j+3*a ≡ 2^d*x [MOD 3^(K+1)]) :
    ∃ y, 3*y+1=2^(d-j)*x ∧ a ≡ 2^j*y [MOD 3^K] ∧ a<2^j*y := by
  have s : 2^j ≡ 2^d*x [MOD 3] := by
    have h := w.of_dvd (dvd_pow_self 3 (by omega : K+1≠0))
    simpa [Nat.ModEq] using h
  rw [←Nat.add_sub_of_le l.le,pow_add,mul_assoc] at s
  have f : 1 ≡ 2^(d-j)*x [MOD 3] :=
    Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_right j)) (by rwa [mul_one])
  let y := (2^(d-j)*x)/3
  have p : 0<y := by
    have v := Nat.lt_pow_self (n:=d-j) (a:=2) (by decide)
    have b := Nat.le_mul_of_pos_right (2^(d-j)) (by omega : 0<x)
    unfold y
    unfold Nat.ModEq at f
    omega
  have e : 3*y+1=2^(d-j)*x := by unfold y;unfold Nat.ModEq at f;omega
  have r : 2^d*x=2^j+3*(2^j*y) := by
    conv => lhs;rw [←Nat.add_sub_of_le l.le,pow_add,mul_assoc,←e]
    ring
  rw [r,pow_succ' 3 K] at w
  have h := Nat.lt_pow_self (n:=j) (a:=2) (by decide)
  exact ⟨y,e,Nat.ModEq.mul_left_cancel' (by decide) (w.add_left_cancel' _),
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right (2^j) p)⟩


theorem inicio (v : a%3=2) (t : 0<K) : ∃ B, 8≤B ∧ ∀ x d, x%3≠0 → B≤d →
    ∃ z, Entra x 1 d z ∧ ∃ r, z=a+3^K*r := by
  obtain ⟨B,f⟩ := seleccion a K
  refine ⟨B+8,by omega,?_⟩
  intro x d u l
  obtain ⟨i,m,w,e⟩ := f x d u (by omega)
  obtain ⟨y,p,q,t'⟩ := un_impar u m w e
  have g : 2^i*y%3=2 := Eq.trans (q.symm.of_dvd (dvd_pow_self 3 t.ne')) v
  have s : y%3≠0 := by
    intro h
    rw [Nat.mul_mod,h,mul_zero] at g
    contradiction
  have j : 3≤2^i := (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have b : 2∣2^i*y := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have c := primera (d:=i) (show Paso x (d-i) y from ⟨by omega,p,s⟩)
    j (show 2^i*y%6=2 by omega)
  rw [Nat.add_sub_of_le w.le] at c
  obtain ⟨r,k⟩ := (Nat.modEq_iff_dvd' t'.le).mp q
  exact ⟨_,c,r,by omega⟩

end CodexBInicioTernario

#print axioms CodexBInicioTernario.uniforme
#print axioms CodexBInicioTernario.inicio

