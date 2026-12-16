/- Una entrada directa desde una consulta menor obliga a pasar por una
   traslación de un camino que termina en 2. Este archivo da la necesidad. -/
import EntradaOchenta

namespace EntradaDirecta
open Salidas TresUnos

def Extremo (k A : Nat) := ∃ l, l<k ∧ (A=9*l+2 ∨ A=81*l+20)
def Entrada (r j : Nat) := ∃ t A, Extremo (3^r*t) A ∧ iterar j A=9*(3^r*t)+2
def Regreso (s d : Nat) := ∃ b, 0<b ∧ iterar d b=2 ∧ peso d b=s

theorem sombra {j A n : Nat} (e : iterar j A=2+3^(peso j A)*n) :
    ∃ b, 0<b ∧ A=b+2^j*n ∧ iterar j b=2 ∧ peso j b=peso j A := by
  induction j generalizing A n with
  | zero =>
    simp only [iterar,peso,Nat.pow_zero,Nat.one_mul] at e
    exact ⟨2,by decide,by simpa using e,rfl,rfl⟩
  | succ j ih =>
    rw [abrir,peso,Nat.pow_add,Nat.mul_assoc] at e
    obtain ⟨b,p,g,a,w⟩ := ih e
    rw [Nat.pow_succ',Nat.mul_assoc]
    by_cases h : A%2=0
    · rw [h,Nat.pow_zero,Nat.one_mul] at g
      have := (show A=2*T A by unfold T; split <;> omega)
      refine ⟨2*b,by omega,by omega,?_⟩
      rw [abrir,peso,peso,paso (x:=2*b) b (by omega),a,w]
      omega
    · rw [show A%2=1 by omega,Nat.pow_one,Nat.mul_left_comm (2^j)] at g
      have := (show 3*A+1=2*T A by unfold T; split <;> omega)
      refine ⟨(2*b-1)/3,by omega,by omega,?_⟩
      rw [abrir,peso,peso,paso (x:=(2*b-1)/3) b (by omega),a,w]
      omega

theorem techo (j b : Nat) : 3^(peso j b)*(b+1) ≤ 2^j*(iterar j b+1) := by
  induction j generalizing b with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have a : 3^(b%2)*(b+1)≤2*(T b+1) := by
      unfold T; split
      · next h => rw [h]; omega
      · rw [show b%2=1 by omega]; omega
    have d := Nat.mul_le_mul_left (3^(peso j (T b))) a
    rw [← Nat.mul_assoc,Nat.mul_left_comm _ 2] at d
    rw [abrir,peso,Nat.pow_add,Nat.pow_succ',Nat.mul_assoc 2]
    exact Nat.le_trans d (Nat.mul_le_mul_left 2 (ih (T b)))

theorem sumarPeso (i j b : Nat) :
    peso (i+j) b=peso i b+peso j (iterar i b) := by
  induction i generalizing b with
  | zero => simp [peso,iterar]
  | succ i ih => rw [Nat.succ_add,peso,peso,abrir,ih]; omega

theorem enDos {j : Nat} (g : iterar j 2=2) : j=2*peso j 2 := by
  have h := EntradaOchenta.ciclos (a:=2) (Or.inr rfl) (j/2)
  by_cases e : j%2=0
  · rw [show j=2*(j/2) by omega] at g ⊢
    rw [h.2]
  · rw [show j=2*(j/2)+1 by omega,sumar,h.1] at g
    contradiction

abbrev Ficha (b d s : Nat) := iterar d b=2 ∧ peso d b=s ∧
  (List.range d).all (fun i => iterar i b != 2)=true

theorem tramo {b d s j : Nat} (p : Ficha b d s) (e : iterar j b=2) :
    j+2*s=d+2*peso j b ∧ s≤peso j b := by
  have h : d≤j := by
    by_cases lt : j<d
    · have a := List.all_eq_true.mp p.2.2 j (List.mem_range.mpr lt)
      simp [e] at a
    · omega
  rw [show j=d+(j-d) by omega] at e ⊢
  rw [sumar,p.1] at e
  rw [sumarPeso,p.1,p.2.1]
  have z := enDos e
  omega

theorem casos {b j : Nat} (u : b%3=2) (p : b<26) (e : iterar j b=2) :
    2*peso j b≤j ∧ (b=20 → 2*peso j b+3≤j ∧ 1≤peso j b) := by
  rcases (show b=2 ∨ b=5 ∨ b=8 ∨ b=11 ∨ b=14 ∨ b=17 ∨ b=20 ∨ b=23 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := tramo (by decide +kernel : Ficha 2 0 0) e; omega
  · have := tramo (by decide +kernel : Ficha 5 3 1) e; omega
  · have := tramo (by decide +kernel : Ficha 8 2 0) e; omega
  · have := tramo (by decide +kernel : Ficha 11 9 4) e; omega
  · have := tramo (by decide +kernel : Ficha 14 11 5) e; omega
  · have := tramo (by decide +kernel : Ficha 17 8 3) e; omega
  · have := tramo (by decide +kernel : Ficha 20 5 1) e; omega
  · have := tramo (by decide +kernel : Ficha 23 10 4) e; omega

theorem margen {w : Nat} (h : 8≤w) : 9*3^w≤4^w := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases u : w+1=8
    · rw [u]; decide
    have := ih (by omega)
    rw [Nat.pow_succ',Nat.pow_succ' (m:=4)]
    omega

theorem veinte {w : Nat} (h : 1≤w) : 9*3^w≤8*4^w := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases u : w+1=1
    · rw [u]; decide
    have := ih (by omega)
    rw [Nat.pow_succ',Nat.pow_succ' (m:=4)]
    omega

theorem corto {r j A t : Nat} (an : Extremo (3^r*t) A)
    (e : iterar j A=9*(3^r*t)+2) (h : peso j A<r+2) :
    r≤7 ∧ 2*r≤j := by
  let w := peso j A
  let q := 3^(r+2-w)*t
  have s : 9*(3^r*t)=3^w*q := by
    unfold q
    rw [← Nat.mul_assoc (3^w),← Nat.pow_add,show w+(r+2-w)=r+2 by unfold w; omega,
        Nat.add_comm r,Nat.pow_add 3 2,Nat.mul_assoc]
  obtain ⟨b,hb,z,d,p⟩ := sombra (n:=q) (by rw [e,Nat.add_comm _ 2]; exact congrArg (2+·) s)
  obtain ⟨l,u,g⟩ := an
  have pos : 0<q := by
    by_cases v : q=0
    · rw [v,Nat.mul_zero] at s; omega
    · omega
  have qr : 3∣q := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤r+2-w by unfold w; omega))
    (Nat.dvd_mul_right _ t)
  have br : b%3=2 := by
    have : 3∣2^j*q := Nat.dvd_trans qr (Nat.dvd_mul_left q _)
    omega
  have c : 2^j<9*3^w := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    rw [Nat.mul_assoc,← s]
    omega
  have a := techo j b
  rw [p,d] at a
  change 3^w*(b+1)≤2^j*3 at a
  have bl : b<26 := by
    by_cases m : 27≤b+1
    · have f := Nat.mul_le_mul_left (3^w) m
      rw [Nat.mul_comm (3^w) 27] at f
      omega
    · omega
  have f := casos br bl d
  rw [p] at f
  change 2*w≤j ∧ (b=20 → 2*w+3≤j ∧ 1≤w) at f
  have bajo : w≤7 := by
    by_cases y : 8≤w
    · have m := Nat.pow_le_pow_right (by decide : 0<2) f.1
      rw [Nat.pow_mul] at m
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (margen y) m) c)
    · omega
  have wr : r≤w := by
    by_cases lt : w<r
    · have qq : 27∣q := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 3≤r+2-w by omega))
        (Nat.dvd_mul_right _ t)
      have : 27∣2^j*q := Nat.dvd_trans qq (Nat.dvd_mul_left q _)
      rcases g with g | g
      · have m : 2^j<3^w := by
          apply Nat.lt_of_mul_lt_mul_right (a:=q)
          rw [← s]; omega
        have y := Nat.le_trans (Nat.pow_le_pow_left (by decide : 3≤4) w)
          (show 4^w≤2^j by
            have l := Nat.pow_le_pow_right (by decide : 0<2) f.1
            rw [Nat.pow_mul] at l; exact l)
        omega
      · obtain ⟨a',d'⟩ := f.2 (by omega)
        have m := Nat.pow_le_pow_right (by decide : 0<2) a'
        rw [Nat.add_comm (2*w),Nat.pow_add,Nat.pow_mul 2 2] at m
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (veinte d') m) c)
    · omega
  omega

theorem sufijo {A j r : Nat} (h : r≤peso j A) :
    ∃ i d, j=i+d ∧ peso d (iterar i A)=r := by
  induction j generalizing A with
  | zero => exact ⟨0,0,rfl,by simp only [peso] at h ⊢; omega⟩
  | succ j ih =>
    by_cases e : r=peso (j+1) A
    · exact ⟨0,j+1,by omega,e.symm⟩
    rw [peso] at h e
    obtain ⟨i,d,l,p⟩ := ih (A:=T A) (by omega)
    exact ⟨i+1,d,by omega,p⟩

theorem cota (i A : Nat) : 2^i*(iterar i A+1)≤3^i*(A+1) := by
  induction i generalizing A with
  | zero => simp [iterar]
  | succ i ih =>
    have h : 2*(T A+1)≤3*(A+1) := by unfold T; split <;> omega
    have d := Nat.mul_le_mul_left (3^i) h
    rw [Nat.mul_left_comm,Nat.mul_left_comm (3^i) 3] at d
    rw [abrir,Nat.pow_succ',Nat.pow_succ' (m:=3),Nat.mul_assoc 2,Nat.mul_assoc 3]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih (T A))) d

theorem necesario {r j : Nat} (h : Entrada r j) :
    (r≤7 ∧ 2*r≤j) ∨
    ∃ i d, j=i+d ∧ Regreso (r+2) d ∧ 2^j<3^(i+r+4) := by
  obtain ⟨t,A,a,e⟩ := h
  by_cases u : peso j A<r+2
  · exact Or.inl (corto a e u)
  obtain ⟨i,d,f,p⟩ := sufijo (by omega : r+2≤peso j A)
  rw [f,sumar] at e
  obtain ⟨b,hb,g,l,w⟩ := sombra (j:=d) (A:=iterar i A) (n:=t)
    (by rw [e,p,Nat.add_comm r,Nat.pow_add 3 2,Nat.mul_assoc,Nat.add_comm _ 2])
  refine Or.inr ⟨i,d,f,⟨b,hb,l,w.trans p⟩,?_⟩
  obtain ⟨m,mk,mA⟩ := a
  have k : A+1≤81*(3^r*t) := by omega
  have bnd := Nat.le_trans (cota i A) (Nat.mul_le_mul_left (3^i) k)
  have s := Nat.mul_lt_mul_of_pos_left (show 2^d*t<iterar i A+1 by omega)
    (Nat.pow_pos (n:=i) (by decide : 0<2))
  have c := Nat.lt_of_lt_of_le s bnd
  apply Nat.lt_of_mul_lt_mul_right (a:=t)
  rw [f,Nat.pow_add 2 i,Nat.add_comm (i+r) 4,Nat.pow_add 3 4,Nat.pow_add 3 i,
      Nat.mul_assoc (2^i),Nat.mul_assoc,Nat.mul_left_comm (3^4),Nat.mul_assoc,Nat.mul_left_comm (3^r) (3^4)]
  exact c

#print axioms sombra
#print axioms casos
#print axioms corto
#print axioms necesario
end EntradaDirecta
