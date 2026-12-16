/- Restos positivos de los visitantes de la racha inicial de y. -/
import MinimoEntrada

namespace RachaDerecha
open Salidas TresUnos EntradaDirecta EntradaMenor

def Molde (i q m : Nat) := Forma q m ∧
    ∀ v a : Nat, 0<v → a+m=q*(2^i*v) → iterar i a+1=3^i*v

theorem patron {i a v : Nat} (h : iterar i a+1=3^i*v) :
    ∃ w m, Molde i (3^w) m ∧ a+m=3^w*(2^i*v) := by
  induction i generalizing a v with
  | zero =>
    simp only [iterar,Nat.pow_zero,Nat.one_mul] at h
    exact ⟨0,1,⟨Or.inl ⟨rfl,rfl⟩,fun _ _ _ g => by simpa only [iterar,Nat.pow_zero,Nat.one_mul] using g⟩,by simpa using h⟩
  | succ i ih =>
    rw [abrir,Nat.pow_succ,Nat.mul_assoc] at h
    obtain ⟨w,m,⟨f,z⟩,p⟩ := ih h
    rw [Nat.mul_left_comm (2^i), Nat.mul_left_comm (3^w)] at p
    rw [Nat.pow_succ',Nat.mul_assoc]
    unfold Forma at f
    unfold T at p
    split at p
    · refine ⟨w+1,2*m,⟨?_,?_⟩,?_⟩
      · unfold Forma; rw [Nat.pow_succ']; omega
      · intro u b hu e
        rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ' (m:=2),Nat.mul_assoc 2,Nat.mul_left_comm (3^w) 2] at e
        rw [abrir, Nat.pow_succ,Nat.mul_assoc, paso (x:=b) (b/2) (by omega)]
        apply z _ _ (by omega)
        rw [Nat.mul_left_comm (2^i) 3,Nat.mul_left_comm (3^w) 3]
        omega
      · rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^w) 2]; omega
    · refine ⟨w,(2*m+1)/3,⟨?_,?_⟩,?_⟩
      · unfold Forma; omega
      · intro u b hu e
        rw [Nat.pow_succ' (m:=2),Nat.mul_assoc 2,Nat.mul_left_comm (3^w) 2] at e
        rw [abrir,Nat.pow_succ,Nat.mul_assoc,paso (x:=b) ((3*b+1)/2) (by omega)]
        apply z _ _ (by omega)
        rw [Nat.mul_left_comm (2^i) 3,Nat.mul_left_comm (3^w) 3]
        omega
      · rw [Nat.mul_left_comm (3^w) 2]; omega

theorem quitar {j A n C : Nat} (pC : 0<C) (e : iterar j A=C+3^(peso j A)*n) :
    ∃ b, 0<b ∧ A=b+2^j*n ∧ iterar j b=C ∧ peso j b=peso j A := by
  induction j generalizing A n with
  | zero =>
    simp only [iterar,peso,Nat.pow_zero,Nat.one_mul] at e
    exact ⟨C,pC,by simpa using e,rfl,rfl⟩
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

def Tabla (b : Nat) : Bool :=
  (iterar 20 b == 1 || iterar 20 b == 2) &&
  (List.range 20).all (fun i => decide (
    20 ≤ iterar i b → peso i b ≤ 5 ∧
    (b%3=2 → peso i b≤4 ∧ (peso i b=4 → b=14))))

theorem pequenos {b j : Nat} (h : 0<b) (l : b<25) (e : 20≤iterar j b) :
    peso j b≤5 ∧ (b%3=2 → peso j b≤4 ∧ (peso j b=4 → b=14)) := by
  have z : (List.range 24).all (fun n => Tabla (n+1))=true := by decide +kernel
  have t := List.all_eq_true.mp z (b-1) (List.mem_range.mpr (by omega))
  rw [show b-1+1=b by omega] at t
  simp only [Tabla,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at t
  by_cases p : j<20
  · exact of_decide_eq_true (List.all_eq_true.mp t.2 j (List.mem_range.mpr p)) e
  rw [show j=20+(j-20) by omega,sumar] at e
  have d := EntradaOchenta.ciclos t.1 ((j-20)/2)
  by_cases q : (j-20)%2=0
  · rw [show j-20=2*((j-20)/2) by omega,d.1] at e
    omega
  · rw [show j-20=2*((j-20)/2)+1 by omega,sumar,d.1] at e
    rcases t.1 with r|r <;> rw [r] at e <;> contradiction

def Sitio (k a : Nat) :=
  (∃ l, l≤k ∧ a=9*l+2) ∨ (∃ l, l<k ∧ a=81*l+20)

theorem corto {k b A t d n : Nat} (a : Sitio k A) (h : 0<b) (z : b<20) (izq : A≤9*k+2 → b<2)
    (u : 20≤iterar d b) (e : A=b+2^d*(3^(n-peso d b)*t))
    (p : peso d b<n) (f : 6≤n) : False := by
  have v := pequenos h (by omega) u
  have g : 3∣A-b := by
    rw [e,Nat.add_sub_cancel_left]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤n-peso d b by omega))
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  have m : b%3=2 := by
    rcases a with ⟨l,_,q⟩|⟨l,_,q⟩ <;> omega
  have r := v.2 m
  have y : 9∣A-b := by
    rw [e,Nat.add_sub_cancel_left]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 2≤n-peso d b by omega))
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  have s : peso d b<4 := by
    rcases a with ⟨l,_,q⟩|⟨l,_,q⟩ <;> omega
  have w : 27∣A-b := by
    rw [e,Nat.add_sub_cancel_left]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 3≤n-peso d b by omega))
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  rcases a with ⟨l,_,q⟩|⟨l,_,q⟩
  · omega
  · omega

theorem bajoPeso {k b A t d n C w : Nat} (a : Sitio k A) (m : 0<k)
    (h : 0<b) (u : iterar d b=C) (l : 20≤C) (c : C+1≤21*3^w)
    (e : A=b+2^d*(3^(n-peso d b)*t)) (p : peso d b<n)
    (f : 6≤n) (s : 3^n*t=3^w*(81*k)) : False := by
  let q := 3^(n-peso d b)*t
  have r : 3^(peso d b)*q = 3^w*(81*k) := by
    unfold q
    rw [← Nat.mul_assoc,Nat.mul_comm (3^(peso d b)),Nat.pow_sub_mul_pow _ (Nat.le_of_lt p),s]
  have bnd := techo d b
  rw [u] at bnd
  have cmp := Nat.le_trans bnd (Nat.mul_le_mul_left (2^d) c)
  have cmp' := Nat.mul_le_mul_right q cmp
  rw [Nat.mul_right_comm (3^(peso d b)),r,Nat.mul_comm 21,Nat.mul_left_comm (2^d),
    Nat.mul_assoc (3^w),Nat.mul_assoc (3^w),Nat.mul_assoc (2^d),Nat.mul_left_comm (2^d) 21] at cmp'
  have y := Nat.le_of_mul_le_mul_left cmp' (Nat.pow_pos (by decide))
  change A=b+2^d*q at e
  have lt : A<81*k := by rcases a with ⟨i,g,eq⟩|⟨i,g,eq⟩ <;> omega
  have z : b<20 := by
    by_cases g : 21≤b+1
    · have := Nat.mul_le_mul_left (81*k) g; omega
    · omega
  have izq : A≤9*k+2 → b<2 := by
    intro v
    by_cases g : 3≤b+1
    · have := Nat.mul_le_mul_left (81*k) g; omega
    · omega
  exact corto a h z izq (by omega) e p f

def Resto (r i D : Nat) := ∃ w m C b, Molde i (3^w) m ∧ C+m=21*3^w ∧
    0<b ∧ iterar D b=C ∧ peso D b=w+r+4

theorem necesario {r t k A i v d : Nat} (h : 2≤r) (p : k=3^r*t) (g : 0<k)
    (z : 81*k+21=2^i*v) (a : Sitio k A)
    (j : iterar (d+i) A=iterar i (81*k+20)) :
    ∃ n D, d=n+D ∧ Resto r i D ∧ 2^d < 3^(n+r+4) := by
  rw [sumar] at j
  have y := Triangulo.racha i (81*k+20) v z
  rw [← j] at y
  obtain ⟨w,m,f,u⟩ := patron y
  have fm := f.1
  unfold Forma at fm
  let C := 21*3^w-m
  have l : 20≤C := by unfold C; omega
  have c : C+1≤21*3^w := by unfold C; omega
  have x : C+m=21*3^w := by unfold C; omega
  have s : 3^(w+r+4)*t=3^w*(81*k) := by
    rw [p,Nat.add_comm (w+r),Nat.pow_add 3 4,Nat.pow_add 3 w,Nat.mul_assoc (3^4),
       Nat.mul_assoc (3^w),Nat.mul_left_comm (3^4)]
  have e : iterar d A=C+3^(w+r+4)*t := by
    rw [← z,Nat.mul_add,Nat.mul_comm (3^w) 21] at u
    rw [s]; omega
  have b : w+r+4≤peso d A := by
    by_cases q : peso d A<w+r+4
    · have tu : iterar d A=C+3^(peso d A)*(3^(w+r+4-peso d A)*t) := by
        rw [← Nat.mul_assoc,Nat.mul_comm (3^(peso d A)),Nat.pow_sub_mul_pow _ (by omega),e]
      obtain ⟨B,hb,he,hi,hw⟩ := quitar (by omega : 0<C) tu
      rw [← hw] at he q
      exact False.elim (bajoPeso a g hb hi l c he q (by omega) s)
    · omega
  obtain ⟨n,D,ed,q⟩ := sufijo b
  have eq : iterar D (iterar n A)=C+3^(peso D (iterar n A))*t := by
    rw [q,← sumar,← ed,e]
  obtain ⟨B,hb,he,hi,hw⟩ := quitar (by omega : 0<C) eq
  refine ⟨n,D,ed,⟨w,m,C,B,f,x,hb,hi,hw.trans q⟩,?_⟩
  have lt : A+1≤81*(3^r*t) := by
    rw [← p]
    rcases a with ⟨b,g1,g2⟩|⟨b,g1,g2⟩ <;> omega
  have s1 := Nat.le_trans (cota n A) (Nat.mul_le_mul_left (3^n) lt)
  have s2 := Nat.mul_lt_mul_of_pos_left (show 2^D*t<iterar n A+1 by omega)
    (Nat.pow_pos (n:=n) (by decide : 0<2))
  apply Nat.lt_of_mul_lt_mul_right (a:=t)
  rw [ed,Nat.pow_add 2 n,Nat.add_comm (n+r) 4,Nat.pow_add 3 4,Nat.pow_add 3 n,
      Nat.mul_assoc (2^n),Nat.mul_assoc,Nat.mul_left_comm (3^4),Nat.mul_assoc,Nat.mul_left_comm (3^r) (3^4)]
  exact Nat.lt_of_lt_of_le s2 s1

theorem piso {r i D : Nat} (h : 2≤r) (p : Resto r i D) : 26*3^(r+4)≤21*2^D := by
  obtain ⟨w,m,C,b,⟨f,_⟩,x,hb,e,y⟩ := p
  unfold Forma at f
  have l : 20≤iterar D b := by omega
  have z : 26≤b+1 := by
    by_cases j : b<25
    · have := (pequenos hb j l).1; omega
    · omega
  have k := techo D b
  rw [e,y,Nat.add_assoc w r,Nat.pow_add 3 w] at k
  have u := Nat.le_trans (Nat.mul_le_mul_left _ z) k
  have j := Nat.le_trans u (Nat.mul_le_mul_left _ (show C+1≤21*3^w by omega))
  rw [Nat.mul_assoc,Nat.mul_comm 21,Nat.mul_left_comm (2^D),Nat.mul_comm (3^(r+4)) 26,
    Nat.mul_comm (2^D) 21] at j
  exact Nat.le_of_mul_le_mul_left j (Nat.pow_pos (by decide))

#print axioms patron
#print axioms quitar
#print axioms pequenos
#print axioms necesario
#print axioms piso
end RachaDerecha
