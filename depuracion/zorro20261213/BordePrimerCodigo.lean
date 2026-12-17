/- Control del extremo 838855. Se recorren todas las bajadas y no se
   usa el algoritmo del reloj para descartar los plazos menores. -/
import PrimerCodigo
namespace BordePrimerCodigo
open Salidas VecinasPrefijo TerminalesHuella IndiceTerminal InduccionImpares PrimerCodigo

def exponente : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,a => if a%2=0 then exponente k (a/2)+1 else 0

def compatible (a m : Nat) :=
  let r := exponente 64 (a+1)
  let u := (a+1)/2^r
  a+1!=2^r*u || u%2!=1 || 3^r*u%4==m

theorem respeta {a F m : Nat} (h : FinImpar a F) (k : F%4=m) :
    compatible a m=true := by
  unfold compatible
  simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  by_cases z : a+1=2^(exponente 64 (a+1))*((a+1)/2^(exponente 64 (a+1)))
  · by_cases e : ((a+1)/2^(exponente 64 (a+1)))%2=1
    · have t := TerminalesHuella.unico h
        (show FinImpar a (3^(exponente 64 (a+1))*((a+1)/2^(exponente 64 (a+1)))) from
          ⟨_,_,z,e,rfl⟩)
      exact Or.inr (by rwa [← t])
    exact Or.inl (Or.inr e)
  exact Or.inl (Or.inl z)

def permitido (v a : Nat) :=
  (!(a==1 || ((a%12==3 || a%12==7) && compatible a 3))) ||
    decide (v≤codigo (if a%3=0 then a/3 else a/6))

def revisar (v : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | f+1,a =>
      permitido v a &&
      (!(a%2==0 || (a>1 && compatible a 1)) || revisar v f (a/2)) &&
      (a≤1 || a%4!=1 || revisar v f ((3*a+1)/4)) &&
      (a%3!=2 || revisar v f ((2*a-1)/3))

def fechas (v f : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,a => revisar v f a && fechas v f n (T a)

theorem noMenor {a l v : Nat} (p : Indice a l) (h : permitido v a=true) :
    v≤codigo l := by
  have t : (a==1 || ((a%12==3 || a%12==7) && compatible a 3))=true := by
    rcases (clase p.1).mp p.2.1 with z|⟨c,F,g,u⟩
    · simp [z]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    exact Or.inr ⟨c,respeta g u⟩
  have d := p.2.2
  have e : (if a%3=0 then a/3 else a/6)=l := by split <;> omega
  simpa only [permitido,t,Bool.not_true,Bool.false_or,decide_eq_true_eq,e] using h

theorem control {v f a s l : Nat} (h : revisar v f a=true)
    (w : Hoja a s) (p : Indice s l) : v≤codigo l := by
  induction f generalizing a with
  | zero => simp [revisar] at h
  | succ f ih =>
    simp only [revisar,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨t,r⟩,d⟩,u⟩ := h
    obtain ⟨⟨_,c⟩,z⟩ := w
    cases c with
    | fin => exact noMenor p t
    | @paso _ b _ _ k y =>
      refine ih ?_ ⟨⟨_,y⟩,z⟩
      rcases k with ⟨e,rfl⟩|j|j|⟨g,_,rfl,F,m,o⟩
      · exact r.resolve_left (by simp [e])
      · rw [show b=(3*a+1)/4 by omega]
        exact d.resolve_left (by omega)
      · rw [show b=(2*a-1)/3 by omega]
        exact u.resolve_left (by omega)
      exact r.resolve_left (by simp [g,respeta m o])

theorem antes {i n v f a s l : Nat} (j : i<n) (p : fechas v f n a=true)
    (w : Hoja (iterar i a) s) (q : Indice s l) : v≤codigo l := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,u⟩ := Bool.and_eq_true_iff.mp p
    cases i with
    | zero => exact control t w q
    | succ i => exact ih (i:=i) (by omega) u w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem tabla : fechas 838855 96 292 33973607=true := by decide +kernel

theorem inferior {H : Nat} (k : H<292) : ¬BajaPropia 838855 H := by
  rintro ⟨s,l,⟨i,j,w⟩,q,h⟩
  rw [show origen 838855=33973607 by decide] at w
  exact Nat.not_lt_of_ge (antes (by omega : i<292) tabla w q) h

private theorem vecina (a r u : Nat) (h : a>1 ∧ a%2=1 ∧ a+1=2^r*u ∧ u%2=1 ∧
    3^r*u%4=1) : Baja a (a/2) :=
  Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,rfl,3^r*u,⟨r,u,h.2.2.1,h.2.2.2.1,rfl⟩,h.2.2.2.2⟩))

private theorem doble (a : Nat) (h : a>1 ∧ a%4=1) : Baja a ((3*a+1)/4) :=
  Or.inr (Or.inl ⟨h.1,h.2,by omega⟩)

private theorem par (a : Nat) (h : a%2=0) : Baja a (a/2) := Or.inl ⟨h,rfl⟩

theorem superior : BajaPropia 838855 292 := by
  have t : Terminal 18315 :=
    (clase (by decide)).mpr (Or.inr ⟨by decide,41211,⟨2,4579,by decide,by decide,by decide⟩,by decide⟩)
  refine ⟨18315,6105,⟨292,Nat.le_refl _,?_⟩,⟨by decide,t,Or.inl rfl⟩,by decide⟩
  rw [show iterar 292 (origen 838855)=26344739 by decide +kernel]
  apply FechasTerminales.paso (vecina 26344739 2 6586185 (by decide))
  apply FechasTerminales.paso (doble 13172369 (by decide))
  apply FechasTerminales.paso (doble 9879277 (by decide))
  apply FechasTerminales.paso (par 7409458 (by decide))
  apply FechasTerminales.paso (doble 3704729 (by decide))
  apply FechasTerminales.paso (vecina 2778547 2 694637 (by decide))
  apply FechasTerminales.paso (doble 1389273 (by decide))
  apply FechasTerminales.paso (vecina 1041955 2 260489 (by decide))
  apply FechasTerminales.paso (doble 520977 (by decide))
  apply FechasTerminales.paso (vecina 390733 1 195367 (by decide))
  apply FechasTerminales.paso (par 195366 (by decide))
  apply FechasTerminales.paso (vecina 97683 2 24421 (by decide))
  apply FechasTerminales.paso (doble 48841 (by decide))
  apply FechasTerminales.paso (vecina 36631 3 4579 (by decide))
  exact ⟨mismo _,t⟩

theorem exacto (H : Nat) : BajaPropia 838855 H ↔ 292≤H := by
  constructor
  · intro p
    exact Nat.le_of_not_gt (fun y => inferior y p)
  intro k
  obtain ⟨s,l,⟨i,j,w⟩,q,h⟩ := superior
  exact ⟨s,l,⟨i,Nat.le_trans j k,w⟩,q,h⟩

end BordePrimerCodigo
#print axioms BordePrimerCodigo.control
#print axioms BordePrimerCodigo.tabla
#print axioms BordePrimerCodigo.superior
#print axioms BordePrimerCodigo.exacto
