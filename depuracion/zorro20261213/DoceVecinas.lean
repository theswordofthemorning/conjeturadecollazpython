/- En 12 módulo 16 hay dos excepciones al contacto ordinario dentro
   del plazo. Ambas quedan cubiertas por las huellas desde H=4. -/
import LimiteVecinas
namespace DoceVecinas
open Salidas RachaVisitante RaicesGrafo InduccionAisladas InduccionTresClases
open LimiteVecinas

theorem contacto {t r u H : Nat} (e : 9*t+7=2^r*u) (o : u%2=1)
    (h : r+6≤H) : Contacto H (16*t+12) (81*(16*t+12)+20) := by
  have b : iterar 4 (81*(16*t+12)+20)=81*t+62 := by
    change T (T (T (T (81*(16*t+12)+20))))=_
    unfold T; repeat' first | omega | split
  have w : iterar (4+r) (81*(16*t+12)+20)+1=3*(3^r*(3*u)) := by
    rw [sumar,b,Nat.mul_left_comm 3 (3^r),← Nat.mul_assoc 3 3]
    apply Triangulo.racha
    rw [Nat.mul_left_comm (2^r)]
    omega
  have l : 3^r%2=1 := by rw [Nat.pow_mod]; simp
  have m : (3^r*(3*u))%2=1 := by rw [Nat.mul_mod,l]; omega
  by_cases v : (3^r*(3*u))%4=3
  · have p : 27*t+20+1=2^r*(3*u) := by rw [Nat.mul_left_comm]; omega
    exact ⟨3*t+2,27*t+20,4+r+2,r+2,by omega,Or.inl (by omega),
      by omega,by omega,unir w (Triangulo.racha _ _ _ p) v⟩
  have p : 108*t+83+1=2^(r+2)*(3*u) := by
    rw [Nat.pow_add,Nat.mul_assoc,← Nat.mul_assoc 4 3,Nat.mul_left_comm (2^r)]
    omega
  have q := Triangulo.racha _ _ _ p
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^r)] at q
  refine ⟨12*t+9,108*t+83,4+r+2,r+2+2,by omega,Or.inl (by omega),
    by omega,by omega,?_⟩
  exact (unir (by rw [q]; omega) w (by omega)).symm

set_option maxHeartbeats 4000000 in
theorem tabla :
    ∀ h ∈ List.range 30, 20≤h → ∀ r ∈ List.range 30, r≤h → 6*h/5<r+6 →
    ∀ u ∈ List.range 4, u%2=1 → 2^r*u%9=7 →
    (r=22 ∧ u=1) ∨ (r=28 ∧ u=1) := by decide +kernel

theorem borde {t r u h : Nat} (e : 9*t+7=2^r*u) (o : u%2=1)
    (a : 20≤h) (w : 16*t+12<2^(h+1)) (v : 6*h/5<r+6) :
    16*t+12=7456540 ∨ 16*t+12=477218588 := by
  have b := cota (h:=h) (n:=r) (s:=u) (by omega) o
  have l : u<4 := by
    apply Nat.lt_of_not_ge
    intro p
    have d := Nat.mul_le_mul_left (2^r) p
    have f := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤r+2 by omega)
    rw [Nat.pow_add 2 r 2,show 2^2=4 by decide] at f
    omega
  rcases tabla h (List.mem_range.mpr (by omega)) a r (List.mem_range.mpr (by omega))
      b v u (List.mem_range.mpr l) o (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

def Excepcion (k H : Nat) := (k=7456540 ∧ H<28) ∨ (k=477218588 ∧ H<34)

theorem ausente {k H : Nat} (p : Excepcion k H) :
    ¬Apoyo k H (81*k+20) ∧ ¬Directa k H := by
  have bajar {m J : Nat} (g : 0<m) (e : pendiente m J=true) (l : H≤J) :
      ¬Apoyo m H (81*m+20) ∧ ¬Directa m H := by
    obtain ⟨u,v⟩ := excluir g e
    constructor
    · rintro (⟨n,b,i,j,t,a,r,s,y⟩|⟨i,r,o,y⟩)
      · exact u (Or.inl ⟨n,b,i,j,t,a,by omega,by omega,y⟩)
      exact u (Or.inr ⟨i,by omega,o,y⟩)
    rintro ⟨i,j,r,s,y⟩
    exact v ⟨i,j,by omega,by omega,y⟩
  rcases p with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact bajar (by decide) uno (by omega)
  exact bajar (by decide) dos (by omega)

theorem exacta {k H : Nat} (e : k%16=12) (p : plazo k≤H) :
    Contacto H k (81*k+20) ↔ ¬Excepcion k H := by
  constructor
  · exact fun c b => (ausente b).1 (Or.inl c)
  intro l
  obtain ⟨t,rfl⟩ : ∃ t, k=16*t+12 := ⟨k/16,by omega⟩
  obtain ⟨r,u,w,o⟩ := factor (a:=9*t+7) (by omega)
  by_cases z : r+6≤H
  · exact contacto w o z
  let k := 16*t+12
  have g : k<2^(altura k+1) := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.le_max_right _ _) 1))
  unfold plazo at p
  have f := borde w o (Nat.le_max_left 20 k.log2) g (by unfold altura at *; unfold k at *; omega)
  unfold Excepcion at l
  rcases f with a|a
  · have q := contacto (t:=466033) (r:=22) (u:=1) (H:=H) (by decide) (by decide) (by omega)
    rw [a]; exact q
  have q := contacto (t:=29826161) (r:=28) (u:=1) (H:=H) (by decide) (by decide) (by omega)
  rw [a]; exact q

theorem plazos : plazo 7456540=26 ∧ plazo 477218588=33 := by decide +kernel

set_option maxRecDepth 5000 in
theorem fin : Ambos 7456540 ∧ Ambos 477218588 :=
  ⟨⟨⟨283,by decide +kernel⟩,⟨302,by decide +kernel⟩⟩,
   ⟨⟨289,by decide +kernel⟩,⟨289,by decide +kernel⟩⟩⟩

#print axioms contacto
#print axioms tabla
#print axioms borde
#print axioms ausente
#print axioms exacta
#print axioms plazos
#print axioms fin
end DoceVecinas
