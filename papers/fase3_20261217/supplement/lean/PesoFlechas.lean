/- Las dos rutas preferidas llevan reloj. R cuesta cero. P, D y V
   cuestan una unidad. En 1 se permite esperar sin activar una fuente. -/
import ExtremosPrefijo
namespace PesoFlechas
open VecinasPrefijo TerminalesHuella FuenteTerminal PrioridadR
open UltimaHoja (ultima)
open Classical in
noncomputable def A (a : Nat) : Nat :=
  if a≤1 then 0
  else if a%3=2 then A ((2*a-1)/3)
  else if a%4=1 then A ((3*a+1)/4)+1
  else if Baja a (a/2) then A (a/2)+1
  else 0
termination_by a
decreasing_by all_goals omega

open Classical in
noncomputable def B (a : Nat) : Nat :=
  if a≤1 then 0
  else if a%4=1 then B ((3*a+1)/4)+1
  else if Baja a (a/2) then B (a/2)+1
  else if a%3=2 then B ((2*a-1)/3)
  else 0
termination_by a
decreasing_by all_goals omega

abbrev Punto := Nat × Nat
noncomputable def I (a i : Nat) : Punto := (inicial a, i+A a)
noncomputable def Z (a i : Nat) : Punto := (ultima a, i+B a)

inductive Avance (U : Nat → Prop) : Punto → Punto → Prop where
  | cero {a} : Avance U a a
  | uno (i) : Avance U (1,i) (1,i+1)
  | arco {n s} (i) : U (24*n+17) → Fuente n s → Avance U (s,i) (I (18*n+13) (i+1))
  | suma {x y z} : Avance U x y → Avance U y z → Avance U x z

def Cubre (U : Nat → Prop) (a : Nat) := ∀ b, Ruta a b → U b

variable {U : Nat → Prop} {a b c i : Nat}

theorem bajar (u : Cubre U a) (h : Baja a b) : Cubre U b :=
  fun _ p => u _ (unir (uno h) p)

theorem ir (h : a%3=2) (d : 3*b+1=2*a) (i : Nat) : I a i=I b i := by
  unfold I
  rw [inversa h d,A,if_neg (by omega : ¬a≤1),if_pos h,show (2*a-1)/3=b by omega]

theorem im (g : 1<a) (r : a%3≠2) (d : a%4≠1) (p : Baja a (a/2)) (i : Nat) :
    I a i=I (a/2) (i+1) := by
  unfold I
  rw [inicial,if_neg (by omega : ¬a≤1),if_neg r,if_neg d,if_pos p,
      A,if_neg (by omega : ¬a≤1),if_neg r,if_neg d,if_pos p,Nat.add_right_comm i 1,Nat.add_assoc]

theorem ip (g : 0<a) (r : a%3≠2) (p : a%2=0) (i : Nat) : I a i=I (a/2) (i+1) :=
  im (by omega) r (by omega) (Or.inl ⟨p,rfl⟩) i

theorem idoble (g : 1<a) (r : a%3≠2) (d : a%4=1) (h : 4*b=3*a+1) (i : Nat) :
    I a i=I b (i+1) := by
  unfold I
  rw [doble g d r,A,if_neg (by omega : ¬a≤1),if_neg r,if_pos d,
      show (3*a+1)/4=b by omega,Nat.add_right_comm i 1,Nat.add_assoc]

theorem zm (g : 1<a) (d : a%4≠1) (p : Baja a (a/2)) (i : Nat) :
    Z a i=Z (a/2) (i+1) := by
  unfold Z
  rw [UltimaHoja.media g d p,B,if_neg (by omega : ¬a≤1),if_neg d,if_pos p,
      Nat.add_right_comm i 1,Nat.add_assoc]

theorem zp (g : 0<a) (p : a%2=0) (i : Nat) : Z a i=Z (a/2) (i+1) :=
  zm (by omega) (by omega) (Or.inl ⟨p,rfl⟩) i

theorem zd (g : 1<a) (d : a%4=1) (h : 4*b=3*a+1) (i : Nat) :
    Z a i=Z b (i+1) := by
  unfold Z
  rw [UltimaHoja.doble d h,B,if_neg (by omega : ¬a≤1),if_pos d,
      show (3*a+1)/4=b by omega,Nat.add_right_comm i 1,Nat.add_assoc]

theorem fin (g : 0<a) (t : Terminal a) (i : Nat) : I a i=(a,i) ∧ Z a i=(a,i) := by
  have d := t ((3*a+1)/4)
  have r := t ((2*a-1)/3)
  have v := t (a/2)
  unfold I Z
  rw [ComponenteTerminal.fija PrioridadR.selector g t,ComponenteTerminal.fija UltimaHoja.selector g t]
  have p : A a=0 ∧ B a=0 := by
    rw [A,B]
    unfold Baja at r d
    split
    · exact ⟨rfl,rfl⟩
    simp [show a%3≠2 by omega,show a%4≠1 by omega]
  rw [p.1,p.2,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem soloR {F : Nat} (p : a%4=3) (f : FinImpar a F) (z : F%4=3) : B a=0 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have k : ¬Baja a (a/2) := by
      rintro (q|q|q|⟨_,_,_,G,h,e⟩)
      · omega
      · omega
      · omega
      have := TerminalesHuella.unico f h
      omega
    rw [B,if_neg (by omega : ¬a≤1),if_neg (by omega : a%4≠1),if_neg k]
    split
    · exact ih _ (by omega) (by omega) (conservar f (by omega))
    rfl

def Encierra (U : Nat → Prop) (a b j : Nat) :=
  (∀ i, Avance U (I a i) (I b (i+j))) ∧ (∀ i, Avance U (Z b (i+j)) (Z a i))

def Reloj (U : Nat → Prop) (a : Nat) :=
  (∀ i, Avance U (I a i) (Z a i)) ∧
  (∀ b, a%3=2 → 3*b+1=2*a → Encierra U a b 0) ∧
  (∀ b, a>1 → a%4=1 → 4*b=3*a+1 → Encierra U a b 1) ∧
  (a>1 → Baja a (a/2) → Encierra U a (a/2) 1)

end PesoFlechas
#print axioms PesoFlechas.fin
#print axioms PesoFlechas.soloR
