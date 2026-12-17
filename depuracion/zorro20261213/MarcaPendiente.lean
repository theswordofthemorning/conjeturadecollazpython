/- Para un mínimo positivo basta vigilar un prefijo fijo y, si se
   entra en 26, la longitud exacta de esa racha impar. -/
import PesoVeintisiete
namespace MarcaPendiente
open Salidas RaicesGrafo Copa TerminalesHuella InduccionImpares
open VecinasPrefijo HuellaPrefijo RedHuellas PesoVeintisiete
variable {v L H a i : Nat}

theorem izquierdo {k x : Nat} (u : k<L) (p : Dentro L H x a)
    (r : a%3≠0) (t : 2*a+1<9*k+2) :
    ∃ l, l<k ∧ Red L H x (9*l+2) := by
  obtain ⟨b,h,w,y⟩ := HuellaPrefijo.anterior r
  have g : 0<a := by omega
  have j : Lado (b/9) b := Or.inl (by omega)
  have c : Cruce 0 a b := ⟨b,⟨0,Nat.le_refl _,h⟩,0,Nat.le_refl _,base _⟩
  obtain ⟨s,⟨m,d,z⟩,q⟩ := (TerminalesHuella.equivalencia g (positivoLado j)).mp c
  have : m=0 := by omega
  subst m
  obtain ⟨n,f,e⟩ := q
  refine ⟨b/9,by omega,?_⟩
  rw [show 9*(b/9)+2=b by omega]
  exact .unir (p s z) (.vuelta (.hoja (by omega : b/9<L) j ⟨n,by omega,e⟩))

theorem suelo (p : ¬Menor v L H) (z : 0<v) (e : Elegido v)
    (u : v<2*L) (d : i≤H) :
    9*(v/2)+2 ≤ 2*iterar i (origen v)+1 := by
  have t : Lado (v/2) (origen v) := by unfold origen Lado; split <;> omega
  have := InduccionImpares.impar e z
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨l,j,r⟩ := izquierdo (by omega : v/2<L) (inicio (by omega) t d) (libre t i) h
  exact AnteriorImpar.derecho (by omega : l<L) (by omega) p r

theorem cuarenta (p : ¬Menor v L H) (z : 0<v) (e : Elegido v)
    (u : v<2*L) (d : 40≤H) :
    ∃ i, 0<i ∧ i≤40 ∧ objetivo (iterar i (origen v)) := by
  have t : Lado (v/2) (origen v) := by unfold origen Lado; split <;> omega
  have j := InduccionImpares.impar e z
  apply Classical.byContradiction
  intro b
  have q : 1<origen v := by unfold origen; split <;> omega
  have l := cae t q fun i a h =>
    ⟨by have := suelo p z e u (show i≤H by omega); omega,fun f => b ⟨i,a,h,f⟩⟩
  have g := suelo p z e u (show 40≤H by omega)
  generalize iterar 40 (origen v)=x at g l
  unfold Elegido at e
  dsimp at e
  unfold origen at l
  split at l <;> omega

theorem bloque {r b : Nat} (h : a%27=26) (w : a+1=2^r*b) (q : b%2=1) :
    (∀ j, j≤r → iterar j a%27=26) ∧ iterar (r+1) a%27=13 ∧ iterar (r+2) a%27=20 := by
  induction r generalizing a b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at w
    have y : T a%27=13 := by unfold T; split <;> omega
    have t : ∀ n, n%27=13 → T n%27=20 := by intro n k; unfold T; split <;> omega
    exact ⟨fun j z => by rw [show j=0 by omega]; exact h,y,t _ y⟩
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at w
    have g : T a%27=26 := by unfold T; split <;> omega
    have s : T a+1=2^r*(3*b) := by rw [Nat.mul_left_comm]; unfold T; split <;> omega
    obtain ⟨j,l,k⟩ := ih g s (by omega)
    refine ⟨?_,by rw [abrir]; exact l,by rw [abrir]; exact k⟩
    rintro (_|i) p
    · exact h
    rw [abrir]
    exact j i (by omega)

end MarcaPendiente
#print axioms MarcaPendiente.izquierdo
#print axioms MarcaPendiente.suelo
#print axioms MarcaPendiente.cuarenta
#print axioms MarcaPendiente.bloque
