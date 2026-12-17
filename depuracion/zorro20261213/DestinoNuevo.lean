/- Si falla la red que reinicia en todas las salidas, pero aumentar
   los índices basta, una fibra nueva tiene hojas en ambos lados del corte. -/
import CambioAltura
namespace DestinoNuevo
open Salidas Copa TerminalesHuella ComponenteTerminal RedHuellas
open MaximoFibra CambioAltura InduccionImpares

variable {L M H h x y s u v : Nat} {P : Nat → Prop}

def Marca (P : Nat → Prop) (x : Nat) := ∃ s, Hoja x s ∧ P s

theorem terminal (t : Terminal s) : Marca P s ↔ P s := by
  constructor
  · rintro ⟨a,⟨⟨n,r⟩,_⟩,q⟩
    cases r with
    | fin => exact q
    | paso b _ => exact (t _ b).elim
  exact fun q => ⟨_,⟨mismo _,t⟩,q⟩

theorem constante (b : ∀ j z, Maximo M H j z →
    ∀ s u, Hojas H z s → Hojas H z u → P s → P u)
    (a : Admite M x) (w : Hojas H x s) : Marca P x ↔ P s := by
  obtain ⟨j,f⟩ := clasificar a
  obtain ⟨z,g⟩ := MaximoFibra.existe f H
  have cubre := (g.2 x f).1
  have r := cubre s w
  constructor
  · rintro ⟨u,t,q⟩
    exact b j z g u s (cubre u ⟨0,Nat.zero_le _,t⟩) r q
  intro q
  obtain ⟨u,t⟩ := hay (admitePos a)
  exact ⟨u,t,b j z g s u r (cubre u ⟨0,Nat.zero_le _,t⟩) q⟩

theorem corte (r : Red M H x y) (a : Marca P x) (c : ¬Marca P y) :
    ∃ j z s u, Maximo M H j z ∧ Hojas H z s ∧ Hojas H z u ∧ P s ∧ ¬P u := by
  apply Classical.byContradiction
  intro q
  have b : ∀ j z, Maximo M H j z →
      ∀ s u, Hojas H z s → Hojas H z u → P s → P u := by
    intro j z f s u w g p
    exact Classical.byContradiction fun d => q ⟨j,z,s,u,f,w,g,p,d⟩
  have estable : ∀ i k, Red M H i k → (Marca P i ↔ Marca P k) := by
    intro i k t
    induction t with
    | hoja l z w =>
      have f := constante b ⟨_,l,z⟩ w
      obtain ⟨_,_,_,d⟩ := w
      exact f.trans (terminal d).symm
    | vuelta _ ih => exact ih.symm
    | unir _ _ ih ij => exact ih.trans ij
  exact c ((estable x y r).mp a)

def DentroSalidas (L H x s : Nat) := Capa L H (Fuera L) x s

theorem nuevo (m : 13≤h) (k : 6*h/5≤H) (a : Admite (2^(h+1)) x)
    (b : Admite (2^(h+1)) y) (r : Red M H x y)
    (d : ¬DentroSalidas (2^(h+1)) H x y) :
    ∃ j z s u, Maximo M H j z ∧ (¬∃ w, Fibra (2^(h+1)) j w) ∧
      Hojas H z s ∧ Hojas H z u ∧ DentroSalidas (2^(h+1)) H x s ∧
      ¬DentroSalidas (2^(h+1)) H x u := by
  have p : Marca (DentroSalidas (2^(h+1)) H x) x := by
    obtain ⟨s,w⟩ := hay (admitePos a)
    exact ⟨s,w,.base (fila a ⟨0,Nat.zero_le _,w⟩)⟩
  have q : ¬Marca (DentroSalidas (2^(h+1)) H x) y := by
    rintro ⟨u,w,g⟩
    exact d (.unir g (.base (.vuelta (fila b ⟨0,Nat.zero_le _,w⟩))))
  obtain ⟨j,z,s,u,f,g,t,w,e⟩ := corte r p q
  refine ⟨j,z,s,u,f,?_,g,t,w,e⟩
  rintro ⟨o,c⟩
  obtain ⟨l,i,rfl,y'⟩ := f.1.2
  exact e (.unir w (repetido m k c y' g t))

theorem real {R : Nat → Nat → Prop} (w : Capa L H R x y) : Junta x y := by
  induction w with
  | base r => exact reunion r
  | @par a i s u _ _ b d =>
    exact TresUnos.trans (SaltoTrece.vuelta (HuellaPrefijo.misma (contiene b)))
      (HuellaPrefijo.misma (contiene d))
  | vuelta _ ih => exact SaltoTrece.vuelta ih
  | unir _ _ ih ij => exact TresUnos.trans ih ij

end DestinoNuevo
#print axioms DestinoNuevo.corte
#print axioms DestinoNuevo.nuevo
#print axioms DestinoNuevo.real
