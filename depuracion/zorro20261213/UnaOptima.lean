/- Gatas y Ratón. Una primera fusión en 145 sin visita de uno a tres
   pasos a ningún sitio izquierdo anterior al 141. Verificación física. -/
import UnaVisita
namespace Franjas.Una.Ejemplo
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def n := 92006672007496341095360177033268757444582395
def m := 64016266852948802663968561572878236326999879

def sin : Nat → Nat → Bool
  | 0,x => n ≤ x
  | k+1,x => n ≤ x && sin k (2*x) && (x%3 != 2 || sin k ((2*x-1)/3))

theorem excluye {k x j u : Nat} (s : sin k x) (b : j≤k)
    (e : iterar j u=x) : n≤u := by
  induction k generalizing j x with
  | zero =>
    rw [show j=0 by omega,iterar] at e
    subst x
    simpa [sin] using s
  | succ k ih =>
    simp only [sin,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at s
    cases j with
    | zero => rw [iterar] at e; exact e.symm ▸ s.1.1
    | succ j =>
      rw [sumar j 1,iterar,iterar] at e
      have z := marcha (iterar j u)
      rw [e] at z
      unfold Paso at z
      rcases z with ⟨_,v⟩|⟨_,v⟩
      · exact ih s.1.2 (j:=j) (by omega) (by omega)
      exact ih (s.2.resolve_left (by omega)) (j:=j) (by omega) (by omega)

def fila (i x y : Nat) : Bool :=
  n≤x && 2*x≤17*n && 2*y≤17*n && (i==145 || x != y) && (141≤i || sin 3 x)

def tabla : Nat → Nat → Nat → Bool
  | 0,x,y => fila 145 x y
  | k+1,x,y => fila (144-k) x y && tabla k (T x) (T y)

theorem lista : tabla 145 n (n+1) = true := by decide +kernel

theorem leer {k x y : Nat} (g : tabla k x y) (hk : k≤145) (i : Nat) (h : i≤k) :
    fila (145-k+i) (iterar i x) (iterar i y) := by
  induction k generalizing i x y with
  | zero =>
    rw [show i=0 by omega,iterar,iterar]
    exact g
  | succ k ih =>
    simp only [tabla,Bool.and_eq_true] at g
    cases i with
    | zero =>
      rw [iterar,iterar,show 145-(k+1)+0=144-k by omega]
      exact g.1
    | succ i =>
      rw [show 145-(k+1)+(i+1)=145-k+i by omega]
      exact ih g.2 (by omega) i (by omega)

theorem optima :
    1<n ∧ Llega n n (n+1) 0 0 145 ∧ (∀ i<145, iterar i n≠iterar i (n+1)) ∧
    0<m ∧ m<n ∧ T m=iterar 141 n ∧
    (∀ i<141, ∀ j≤3, ∀ u<n, iterar j u≠iterar i n) := by
  have h := leer lista (by decide)
  simp only [Nat.sub_self,Nat.zero_add,fila,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  refine ⟨by decide +kernel,⟨?_,by decide +kernel,by decide +kernel⟩,?_,
          by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i hi
    have z := h i hi
    exact ⟨z.1.1.1.1,z.1.1.1.2,z.1.1.2⟩
  · intro i hi
    exact (h i (by omega)).1.2.resolve_left (by omega)
  · intro i hi j hj u hu e
    have a := (h i (by omega)).2.resolve_left (by omega)
    exact Nat.not_lt_of_le (excluye a hj e) hu

#print axioms optima
end Franjas.Una.Ejemplo
