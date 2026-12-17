/- Desde el paso anterior a la salida hasta el encuentro,
   a partir del segundo paso sólo hay una posible visita intermedia. -/
import DescensoAnidado
import SincroniaHuellas
namespace VisitasSalida
open Salidas VecinasPrefijo SalidaTerminal TerminalesHuella
variable {a b x n i j k r : Nat}

def Marca (x i : Nat) := iterar i x%27=20

theorem separacion (p : Marca x i) (q : Marca x j) (h : i<j) : i+3≤j := by
  apply Nat.le_of_not_gt
  intro w
  unfold Marca at *
  rcases show j=i+1 ∨ j=i+2 by omega with e|e
  · rw [e,sumar] at q
    change T (iterar i x)%27=20 at q
    unfold T at q
    split at q <;> omega
  rw [e,sumar] at q
  change T (T (iterar i x))%27=20 at q
  unfold T at q
  split at q <;> split at q <;> omega

def Interior (x n r : Nat) :=
  4≤r ∧ iterar r x=27*n+20 ∧ ∀ i, 2≤i → i<r → Marca x i →
    i=4 ∧ x%3=2 ∧ T x%27≠20 ∧ ∃ k, x=16*k+3 ∧ k%3=2

theorem corta (n : Nat) : Interior (16*n+11) n 4 := by
  have p : T (16*n+11)=24*n+17 := Salidas.paso _ (by omega)
  have q : T (24*n+17)=36*n+26 := Salidas.paso _ (by omega)
  have u : T (36*n+26)=18*n+13 := Salidas.paso _ (by omega)
  have v : T (18*n+13)=27*n+20 := Salidas.paso _ (by omega)
  refine ⟨by decide,?_,?_⟩
  · change T (T (T (T (16*n+11))))=_
    rw [p,q,u,v]
  rintro (_|_|_|_|i) h t z <;> try omega
  · change T (T (16*n+11))%27=20 at z
    rw [p,q] at z
    omega
  change T (T (T (16*n+11)))%27=20 at z
  rw [p,q,u] at z
  omega

theorem larga (n : Nat) : Interior (32*n+23) n 5 := by
  have p : T (32*n+23)=48*n+35 := Salidas.paso _ (by omega)
  have q : T (48*n+35)=72*n+53 := Salidas.paso _ (by omega)
  have u : T (72*n+53)=108*n+80 := Salidas.paso _ (by omega)
  have v : T (108*n+80)=54*n+40 := Salidas.paso _ (by omega)
  have w : T (54*n+40)=27*n+20 := Salidas.paso _ (by omega)
  refine ⟨by decide,?_,?_⟩
  · change T (T (T (T (T (32*n+23)))))=_
    rw [p,q,u,v,w]
  rintro (_|_|_|_|_|i) h t z <;> try omega
  · change T (T (32*n+23))%27=20 at z
    rw [p,q] at z
    omega
  · change T (T (T (32*n+23)))%27=20 at z
    rw [p,q,u] at z
    omega
  change T (T (T (T (32*n+23))))%27=20 at z
  rw [p,q,u,v] at z
  omega

theorem levanta (w : Interior (6*k+1) n r) : Interior (16*k+3) n (r+3) := by
  have p : T (16*k+3)=24*k+5 := Salidas.paso _ (by omega)
  have q : T (24*k+5)=36*k+8 := Salidas.paso _ (by omega)
  have u : T (36*k+8)=18*k+4 := Salidas.paso _ (by omega)
  have v : T (18*k+4)=9*k+2 := Salidas.paso _ (by omega)
  have t : T (6*k+1)=9*k+2 := Salidas.paso _ (by omega)
  have e : ∀ j, 1≤j → iterar (j+3) (16*k+3)=iterar j (6*k+1) := by
    rintro (_|j) h
    · omega
    rw [abrir,p,abrir,q,abrir,u,abrir,v,abrir,t]
  obtain ⟨l,g,y⟩ := w
  refine ⟨by omega,by rw [e r (by omega),g],?_⟩
  rintro (_|_|_|_|_|i) h b z <;> try omega
  · change T (T (16*k+3))%27=20 at z
    rw [p,q] at z
    omega
  · change T (T (T (16*k+3)))%27=20 at z
    rw [p,q,u] at z
    omega
  · change T (T (T (T (16*k+3))))%27=20 at z
    rw [p,q,u,v] at z
    exact ⟨rfl,by omega,by rw [p]; omega,k,rfl,by omega⟩
  unfold Marca at z
  rw [e (i+2) (by omega)] at z
  have := (y (i+2) (by omega) (by omega) z).2.1
  omega

theorem interior (h : Reduce a n) : ∃ r, Interior a n r := by
  induction h with
  | once n => exact ⟨4,corta n⟩
  | veintitres n => exact ⟨5,larga n⟩
  | tres _ ih =>
    obtain ⟨r,h⟩ := ih
    exact ⟨r+3,levanta h⟩

end VisitasSalida

#print axioms VisitasSalida.separacion
#print axioms VisitasSalida.interior
