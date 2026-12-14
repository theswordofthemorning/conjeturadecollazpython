/- Tritonas y Vicuñas. Ordenar las peticiones por un representante
   intermedio de la sucesión de pasos impares. Sólo Lean base. -/
import Intercambios

namespace Orden
open IgualdadIdentitaria Salidas QuinceMenos Intercambios

/-- Argumentos con los que se puede iniciar la inducción. -/
def Entrada (z : Nat) : Prop := 3 ∣ z+1 ∧ (z%2=0 ∨ 81 ∣ z+1)

/-- Tras normalizar z hasta el siguiente par x, se llega al sitio físico. -/
theorem salida {z : Nat} (hz : 0<z) (he : Entrada z) :
    ∃ j q x : Nat, z+1=2^j*q ∧ x+1=3^j*q ∧ 0<x ∧ x%2=0 ∧
      3 ∣ x+1 ∧ (0<j → 3^(j+4) ∣ x+1) ∧ (P z ↔ P x) := by
  obtain ⟨j,q,x,a,_,b,c,d,e⟩ := par_siguiente hz
  refine ⟨j,q,x,a,b,c,d,?_,?_,e⟩
  · cases j with
    | zero => simp at a b; exact (show x+1=z+1 by omega).symm ▸ he.1
    | succ j =>
      rw [b,Nat.pow_succ',Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
  intro hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have impar : z%2=1 := by rw [Nat.pow_succ',Nat.mul_assoc] at a; omega
  have dv : 81 ∣ z+1 := he.2.resolve_left (by omega)
  rw [a] at dv
  have aux : ∀ l : Nat, 81 ∣ 2^l*q → 81 ∣ q := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      intro hd
      apply ih
      omega
  rw [b,Nat.pow_add]
  exact Nat.mul_dvd_mul_left _ (aux _ dv)

/-- P se transporta por cualquier tramo de pasos impares comunes. -/
theorem transportar {y r b : Nat} (h : y+1=2^r*b) :
    ∃ w, w+1=3^r*b ∧ (P y ↔ P w) := by
  have iz := repetir vuelta1 r y b h
  have de := repetir vuelta1 r (3*y+2) (3*b) (by rw [Nat.mul_left_comm,←h]; omega)
  rw [Nat.one_mul] at iz de
  rw [Nat.mul_left_comm] at de
  refine ⟨iterar r y,iz,?_⟩
  unfold P
  rw [mover y _ r,show iterar r (3*y+2)=3*iterar r y+2 by omega]

theorem recortar {y : Nat} (hy : 0<y) (m : Nat) (hm : m=2 ∨ m=3)
    (hd : 3^(4-m) ∣ y+1) :
    ∃ r b w : Nat, r≤m ∧ y+1=2^r*b ∧ w+1=3^r*b ∧ 0<w ∧ Entrada w ∧ (P y ↔ P w) := by
  obtain ⟨s,q,a,hq⟩ := Cimas.quita (show 0<y+1 by omega)
  let r := min s m
  let b := 2^(s-r)*q
  have e : y+1=2^r*b := by
    unfold b
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (show r≤s by unfold r; omega),←a]
  obtain ⟨w,f,p⟩ := transportar e
  have le : 2^r*b ≤ 3^r*b := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by decide) r)
  have dv : 3^(4-m) ∣ b := by
    rw [e] at hd
    have aux : ∀ i, 3^(4-m) ∣ 2^i*b → 3^(4-m) ∣ b := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.pow_succ',Nat.mul_assoc]
        intro h
        apply ih
        rcases hm with rfl|rfl <;> simp only [Nat.reduceSub,Nat.reducePow] at h ⊢ <;> omega
    exact aux _ hd
  refine ⟨r,b,w,by unfold r; omega,e,f,by omega,?_,p⟩
  constructor
  · rw [f]
    exact Nat.dvd_trans (show 3 ∣ b by
      rcases hm with rfl|rfl <;> simp only [Nat.reduceSub,Nat.reducePow] at dv <;> omega)
      (Nat.dvd_mul_left _ _)
  · by_cases h : r=m
    · right
      rw [f,h]
      have d := Nat.mul_dvd_mul_left (3^m) dv
      rw [← Nat.pow_add,Nat.add_sub_of_le (show m≤4 by omega)] at d
      exact d
    left
    have ib : b=q := by unfold b; rw [show s-r=0 by unfold r at *; omega]; simp
    rw [ib] at f
    have v : (3^r*q)%2=1 := by
      rw [Nat.mul_mod,Nat.pow_mod,hq]
      simp
    omega

/-- Basta un testigo de una de las franjas de congruencias. -/
def Borde (x y m : Nat) : Prop :=
  ∃ r, r≤m ∧ 2^r ∣ y+1 ∧ 3^(11-m-r) ∣ x+1

def Pendiente (x : Nat) : Prop :=
  (∀ t, x=56+64*t → Borde x (8+9*t) 2) ∧
  (∀ t, x=108+128*t → Borde x (23+27*t) 3)

theorem cota {x y j m r b : Nat} (p : 0<j → 3^(j+4) ∣ x+1)
    (hm : m=2 ∨ m=3) (hr : r≤m) (e : y+1=2^r*b) (h : ¬Borde x y m) :
    j+r+m≤6 := by
  by_cases g : 7≤j+r+m
  · exfalso
    exact h ⟨r,hr,⟨b,e⟩,Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 11-m-r≤j+4 by omega))
      (p (by omega))⟩
  omega

theorem baja {x y z w j r m b q : Nat}
    (az : z+1=2^j*q) (ax : x+1=3^j*q) (ay : y+1=2^r*b) (aw : w+1=3^r*b)
    (tipo : (m=2 ∧ 64*(y+1)=9*x+72 ∧ 56≤x) ∨
            (m=3 ∧ 128*(y+1)=27*x+156 ∧ 108≤x))
    (hr : r≤m) (h : j+r+m≤6) : w<z := by
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  have hv : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases hj with rfl|rfl|rfl|rfl|rfl <;>
    rcases hv with rfl|rfl|rfl|rfl <;>
    simp only [Nat.reducePow] at az ax ay aw <;> omega

/-- La unidad ternaria que dejan los dos intercambios. -/
def Marca (x : Nat) : Prop := ∃ k a, x+1=3^k*a ∧ (2^k*a)%3=1

theorem conserva {x y j b : Nat} (hx : Marca x)
    (e : x+1=2^j*b) (f : y+1=3^j*b) : Marca y := by
  obtain ⟨k,a,g,h⟩ := hx
  have cop : (3^k).Coprime (2^j) :=
    ((by decide : Nat.Coprime 3 2).pow_left k).pow_right j
  obtain ⟨c,hc⟩ := cop.dvd_of_dvd_mul_left (show 3^k ∣ 2^j*b from ⟨a,e.symm.trans g⟩)
  rw [hc,Nat.mul_left_comm] at e
  have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<3)) (g.symm.trans e)
  refine ⟨k+j,c,?_,?_⟩
  · rw [f,hc,Nat.mul_left_comm,Nat.pow_add,Nat.mul_assoc]
  · rw [Nat.pow_add,Nat.mul_assoc,←eq,h]

theorem marca_seis {x t : Nat} (e : x=56+64*t) (dv : 3 ∣ x+1) : Marca (8+9*t) := by
  exact ⟨2,t+1,by omega,by omega⟩

theorem marca_siete (t : Nat) : Marca (23+27*t) := by
  exact ⟨1,8+9*t,by omega,by omega⟩

theorem desciende {z x j q : Nat} (az : z+1=2^j*q) (ax : x+1=3^j*q)
    (p : 0<j → 3^(j+4) ∣ x+1) (dv : 3 ∣ x+1) (h : ¬Pendiente x) :
    ∃ w, 0<w ∧ w<z ∧ Entrada w ∧ Marca w ∧ (P x ↔ P w) := by
  have casos : (∃ t, x=56+64*t ∧ ¬Borde x (8+9*t) 2) ∨
               (∃ t, x=108+128*t ∧ ¬Borde x (23+27*t) 3) := by
    by_cases a : ∀ t, x=56+64*t → Borde x (8+9*t) 2
    · right
      apply Classical.byContradiction
      intro b
      apply h
      exact ⟨a,fun t e => Classical.byContradiction (fun f => b ⟨t,e,f⟩)⟩
    left
    apply Classical.byContradiction
    intro b
    exact a (fun t e => Classical.byContradiction (fun f => b ⟨t,e,f⟩))
  rcases casos with ⟨t,e,hb⟩|⟨t,e,hb⟩
  · obtain ⟨r,b,w,hr,ay,aw,hw,he,eq⟩ := recortar (show 0<8+9*t by omega) 2
      (by decide) (by change 9 ∣ 8+9*t+1; omega)
    have bound := cota p (by decide) hr ay hb
    exact ⟨w,hw,baja az ax ay aw (Or.inl ⟨rfl,by omega,by omega⟩) hr bound,he,
      conserva (marca_seis e dv) ay aw,(show P x ↔ P (8+9*t) by rw [e]; exact seis t).trans eq⟩
  · obtain ⟨r,b,w,hr,ay,aw,hw,he,eq⟩ := recortar (show 0<23+27*t by omega) 3
      (by decide) (by change 3 ∣ 23+27*t+1; omega)
    have bound := cota p (by decide) hr ay hb
    exact ⟨w,hw,baja az ax ay aw (Or.inr ⟨rfl,by omega,by omega⟩) hr bound,he,
      conserva (marca_siete t) ay aw,(show P x ↔ P (23+27*t) by rw [e]; exact siete t).trans eq⟩

theorem reduccion :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Pendiente x → P x := by
  constructor
  · intro c x hx _ _ _
    exact identicos_trans ((llega_a_1_iff _).mp (c x hx))
      (identicos_symm ((llega_a_1_iff _).mp (c (3*x+2) (by omega))))
  intro h
  have baja_entrada : ∀ z, 0<z → Entrada z → P z := by
    intro z
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro hz he
      obtain ⟨j,q,x,az,ax,hx,par,dv,p,e⟩ := salida hz he
      apply e.mpr
      by_cases f : x%4=2
      · exact fusion f
      by_cases g : Pendiente x
      · exact h x hx (by omega) dv g
      obtain ⟨w,hw,lt,ew,_,eq⟩ := desciende az ax p dv g
      exact eq.mpr (ih w lt hw ew)
  apply collatz_iff_ley_en_3_y_7.mpr
  intro n hn hc
  let u := n/2
  have hu : 0<u := by unfold u; omega
  obtain ⟨s,q,v,a,_,b,hv,hp,eq⟩ := par_siguiente hu
  have dv : 3 ∣ v+1 := by
    cases s with
    | zero => simp at a; unfold u at *; omega
    | succ i =>
      rw [b,Nat.pow_succ',Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
  have hn' := adelante 1 n
  rw [iterar,iterar,Salidas.paso (3*u+2) (by unfold u; omega)] at hn'
  exact ⟨u,hu,by unfold u; omega,identicos_trans hn'
    (identicos_symm (eq.mpr (baja_entrada v hv ⟨dv,Or.inl hp⟩)))⟩

def Seleccion (x : Nat) : Prop :=
  Pendiente x ∧
  (∀ t, x=56+64*t → Marca x ∧ ¬Gana (8+9*t)) ∧
  (∀ t, x=108+128*t → Marca x ∧ ¬Gana (23+27*t))

theorem seleccion :
    Collatz ↔ ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Seleccion x → P x := by
  rw [reduccion]
  constructor
  · exact fun h x hx he dv g => h x hx he dv g.1
  intro h
  have marcadas : ∀ z, 0<z → Entrada z → Marca z → P z := by
    intro z
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro hz he hm
      obtain ⟨j,q,x,az,ax,hx,par,dv,p,e⟩ := salida hz he
      apply e.mpr
      by_cases f : x%4=2
      · exact fusion f
      by_cases g : Pendiente x
      · have m := conserva hm az ax
        by_cases a : ∃ t, x=56+64*t ∧ Gana (8+9*t)
        · obtain ⟨t,u,b⟩ := a
          rw [u]
          exact (seis t).mpr (por_fusion b)
        by_cases b : ∃ t, x=108+128*t ∧ Gana (23+27*t)
        · obtain ⟨t,u,c⟩ := b
          rw [u]
          exact (siete t).mpr (por_fusion c)
        exact h x hx (by omega) dv ⟨g, fun t u => ⟨m,fun c => a ⟨t,u,c⟩⟩,
          fun t u => ⟨m,fun c => b ⟨t,u,c⟩⟩⟩
      obtain ⟨w,hw,lt,ew,mw,eq⟩ := desciende az ax p dv g
      exact eq.mpr (ih w lt hw ew mw)
  intro x hx hp dv g
  by_cases a : ∃ t, x=56+64*t
  · obtain ⟨t,e⟩ := a
    obtain ⟨r,b,w,_,ay,aw,hw,he,eq⟩ := recortar (show 0<8+9*t by omega) 2
      (by decide) (by change 9 ∣ 8+9*t+1; omega)
    rw [e]
    exact (seis t).mpr (eq.mpr (marcadas w hw he (conserva (marca_seis e dv) ay aw)))
  by_cases b : ∃ t, x=108+128*t
  · obtain ⟨t,e⟩ := b
    obtain ⟨r,u,w,_,ay,aw,hw,he,eq⟩ := recortar (show 0<23+27*t by omega) 3
      (by decide) (by change 3 ∣ 23+27*t+1; omega)
    rw [e]
    exact (siete t).mpr (eq.mpr (marcadas w hw he (conserva (marca_siete t) ay aw)))
  exact h x hx hp dv ⟨g,fun t u => False.elim (a ⟨t,u⟩),fun t u => False.elim (b ⟨t,u⟩)⟩

#print axioms salida
#print axioms transportar
#print axioms recortar
#print axioms cota
#print axioms baja
#print axioms desciende
#print axioms reduccion
#print axioms conserva
#print axioms marca_seis
#print axioms marca_siete
#print axioms seleccion
end Orden
