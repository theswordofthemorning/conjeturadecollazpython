import CodexBDosOrdenesUnPeso

/- Codex B · Todas las clases de q con un mismo plazo y un mismo
   peso. Se pueden prescribir además los últimos tritos iguales a -1. -/
namespace CodexBCubrirSinDesfase
open CodexBSemillaDeProgresion
open CodexBDosOrdenesUnPeso (pareja crece fija tamano)
open Set
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar peso
variable {a M h q d p z n P k : ℕ}
set_option maxHeartbeats 1500000

def posibles (a M h q d p : ℕ) :=
  {r | ∃ y, Semilla a M h q d p y ∧ y%q=r}

theorem dentro (l : 0<q) : posibles a M h q d p⊆Iio q := by
  rintro _ ⟨y,_,rfl⟩
  exact Nat.mod_lt y l

theorem sube (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (e : (posibles a M h q d p).Nonempty) :
    min q ((posibles a M h q d p).ncard+1)≤(posibles a M h q (d+2) (p+1)).ncard := by
  apply crece l c (dentro l) (dentro l) e
  · rintro _ ⟨y,r,rfl⟩
    obtain ⟨v,h,f⟩ := (pareja o r).1
    exact ⟨_,⟨v,h,rfl⟩,((Nat.mod_modEq v q).mul_left 4).trans
      (f.trans (((Nat.mod_modEq y q).mul_left 3).add_right 1).symm)⟩
  rintro _ ⟨y,r,rfl⟩
  obtain ⟨v,h,f⟩ := (pareja o r).2
  exact ⟨_,⟨v,h,rfl⟩,((Nat.mod_modEq v q).mul_left 4).trans
    (f.trans ((((Nat.mod_modEq y q).mul_left 3).add_right 1).add_right 1).symm)⟩

theorem cuenta (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (s : Semilla a M h q d p z) (n : ℕ) :
    min q (n+1)≤(posibles a M h q (d+2*n) (p+n)).ncard := by
  induction n with
  | zero =>
    simp only [mul_zero,add_zero]
    have r := (ncard_pos ((Set.finite_Iio q).subset
      (dentro (a:=a) (M:=M) (h:=h) (d:=d) (p:=p) l))).mpr ⟨_,z,s,rfl⟩
    omega
  | succ n ih =>
    have r : (posibles a M h q (d+2*n) (p+n)).Nonempty :=
      (ncard_pos ((Set.finite_Iio q).subset (dentro l))).mp (by omega)
    have g := sube l o c r
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc p n]
    omega

theorem cubre (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (s : Semilla a M h q d p z) (r : ℕ) :
    ∃ y, Semilla a M h q (d+2*(q-1)) (p+(q-1)) y ∧ y ≡ r [MOD q] := by
  have g := cuenta l o c s (q-1)
  rw [Nat.sub_add_cancel l,min_self] at g
  have e := Set.eq_of_subset_of_ncard_le
    (dentro (a:=a) (M:=M) (h:=h) (d:=d+2*(q-1)) (p:=p+(q-1)) l)
    (by rw [tamano];exact g) (Set.finite_Iio q)
  have v : r%q ∈ posibles a M h q (d+2*(q-1)) (p+(q-1)) := by
    rw [e];exact Nat.mod_lt _ l
  exact v

theorem termina (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (s : Semilla a M h q d p z) (k r : ℕ) :
    ∃ y, Semilla a M h q (d+2*(q-1)+k) (p+(q-1)+k) y ∧ y ≡ r [MOD q] ∧ 3^k∣y+1 := by
  induction k generalizing r with
  | zero =>
    obtain ⟨y,t,f⟩ := cubre l o c s r
    exact ⟨y,t,f,by simp⟩
  | succ k ih =>
    obtain ⟨b,_,e⟩ := fija l c 1 (2*r)
    obtain ⟨y,t,f,h⟩ := ih b
    obtain ⟨x,u,g,z⟩ := impar o t
    exact ⟨x,u,Nat.ModEq.cancel_left_of_coprime o.symm
      (g.trans (((f.mul_left 3).add_right 1).trans e)),z _ (by omega) h⟩

theorem normaliza (o : Nat.Coprime 2 q) (s : Semilla a M h q d p z)
    (l : p≤P) (u : P≤p+n) : ∃ y, Semilla a M h q (d+n) P y := by
  induction n generalizing P with
  | zero => rw [show P=p by omega];exact ⟨z,s⟩
  | succ n ih =>
    by_cases b : P≤p+n
    · obtain ⟨y,t⟩ := ih l b
      obtain ⟨v,g,_⟩ := par o t
      exact ⟨v,g⟩
    obtain ⟨y,t⟩ := ih (P:=P-1) (by omega) (by omega)
    obtain ⟨v,g,_⟩ := impar o t
    rw [Nat.sub_add_cancel (by omega : 1≤P)] at g
    exact ⟨v,g⟩

theorem uniforme (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (f : a<B d h q) (m : d≤P) (u : P≤n) (k r : ℕ) :
    ∃ y, Semilla a (B d h q) h q (d+n+2*(q-1)+k) (P+(q-1)+k) y ∧
      y ≡ r [MOD q] ∧ 3^k∣y+1 := by
  obtain ⟨v,t⟩ := normaliza o (inicio f) ((CodexBTrazo.cota _ _).trans m)
    (u.trans (Nat.le_add_left _ _))
  exact termina l o c t k r

end CodexBCubrirSinDesfase
#print axioms CodexBCubrirSinDesfase.dentro
#print axioms CodexBCubrirSinDesfase.sube
#print axioms CodexBCubrirSinDesfase.cuenta
#print axioms CodexBCubrirSinDesfase.cubre
#print axioms CodexBCubrirSinDesfase.termina
#print axioms CodexBCubrirSinDesfase.normaliza
#print axioms CodexBCubrirSinDesfase.uniforme
