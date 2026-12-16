/- Con índices auxiliares libres, hasta el plazo cero genera todas
   las reuniones verdaderas. La cota del índice sí importa. -/
import VentanaRed
namespace RedSinPlazo
open Salidas Copa RaicesGrafo TerminalesHuella FechasTerminales RedHuellas

theorem doble {a s : Nat} (r : Hoja a s) : Hoja (2*a) s :=
  FechasTerminales.paso (Or.inl ⟨by omega,by omega⟩) r

theorem origen {z : Nat} (h : z%3=2) :
    ∃ b, b%9=2 ∧ b≤16*z ∧ ∀ s, Hoja z s → Hoja b s := by
  rcases (show z%9=2 ∨ z%9=5 ∨ z%9=8 by omega) with u|u|u
  · exact ⟨z,u,by omega,fun _ v => v⟩
  · exact ⟨2*(2*z),by omega,by omega,fun _ v => doble (doble v)⟩
  exact ⟨2*(2*(2*(2*z))),by omega,by omega,fun _ v => doble (doble (doble (doble v)))⟩

theorem siguiente {L H x a : Nat} (p : Dentro L H x a) (g : 0<a)
    (t : Nueva a → 16*T a<9*L+2) : Dentro L H x (T a) := by
  by_cases h : Nueva a
  · have q := FechasTerminales.ocho g h
    have w : a%2=1 := by omega
    have c : T a%3=2 := by unfold T; split <;> omega
    obtain ⟨b,r,m,d⟩ := origen c
    have j : Lado (b/9) b := Or.inl (by omega)
    have lt : b/9<L := by have := t h; omega
    obtain ⟨s,v⟩ := hay g
    have u : Hojas H b s := ⟨0,Nat.zero_le _,d _ (FechasTerminales.paso (impar w) v)⟩
    have z : Red L H x b := .unir (p s v) (.vuelta (.hoja lt j u))
    exact fun _ e => .unir z (.hoja lt j ⟨0,Nat.zero_le _,d _ e⟩)
  exact fun s v => p s (Classical.byContradiction fun e => h ⟨s,v,e⟩)

theorem altura {L H k x : Nat} (n : Nat) (p : Lado k x) (g : k<L)
    (t : ∀ i, H≤i → i<n → Nueva (iterar i x) → 16*iterar (i+1) x<9*L+2) :
    Dentro L H x (iterar n x) := by
  induction n with
  | zero => exact inicio g p (Nat.zero_le _)
  | succ n ih =>
    by_cases f : n<H
    · exact inicio g p (by omega)
    have u := ih fun i a b => t i a (by omega)
    have v := t n (by omega) (by omega)
    rw [sumar n 1] at v ⊢
    exact siguiente u (positivo (positivoLado p) _) v

theorem techo (x n : Nat) : ∃ M, ∀ i, i≤n → iterar i x≤M := by
  induction n with
  | zero => exact ⟨x,fun i h => by rw [show i=0 by omega]; exact Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨M,p⟩ := ih
    refine ⟨M+iterar (n+1) x,fun i h => ?_⟩
    by_cases e : i=n+1
    · rw [e]; omega
    have := p i (by omega)
    omega

theorem equivalentes {k l x y : Nat} (H : Nat) (p : Lado k x) (q : Lado l y) :
    Junta x y ↔ ∃ L, k<L ∧ l<L ∧ Red L H x y := by
  constructor
  · rintro ⟨i,j,e⟩
    obtain ⟨A,a⟩ := techo x i
    obtain ⟨B,b⟩ := techo y j
    let L := k+l+2*(A+B)+1
    have u : k<L := by unfold L; omega
    have v : l<L := by unfold L; omega
    have d : Dentro L H x (iterar i x) := altura i p u fun n _ h _ => by
      have := a (n+1) (by omega)
      unfold L; omega
    have f : Dentro L H y (iterar j y) := altura j q v fun n _ h _ => by
      have := b (n+1) (by omega)
      unfold L; omega
    rw [e] at d
    obtain ⟨s,w⟩ := hay (positivo (positivoLado q) j)
    exact ⟨L,u,v,.unir (d s w) (.vuelta (f s w))⟩
  rintro ⟨_,_,_,r⟩
  exact reunion r

#print axioms origen
#print axioms siguiente
#print axioms altura
#print axioms equivalentes
end RedSinPlazo
