/- Dos fuentes cerradas detrás de vecinos que ya bajaron.
   El techo cobra sólo la etiqueta máxima de un vértice. -/
import TechoLazo
namespace DobleLazo
open VecinasPrefijo TerminalesHuella TechoTerminal MinimosTecho
variable {q u M a z : Nat}

theorem par (p : 0<a) (e : a=2*z) (m : a≤M) : Red M a z :=
  .baja p m (Or.inl ⟨by omega,by omega⟩)

theorem d (p : 1<a) (e : 4*z=3*a+1) (m : a≤M) : Red M a z :=
  .baja (by omega) m (Or.inr (Or.inl ⟨p,by omega,e⟩))

theorem r (p : 0<a) (e : 3*z+1=2*a) (m : a≤M) : Red M a z :=
  .baja p m (Or.inr (Or.inr (Or.inl ⟨by omega,e⟩)))

theorem cinco (g : 11≤q) (h : 8*u+1=3*q) (b : 6*q-1≤M) :
    Red M (4*q-2) u ∧ Red M (4*q-1) (9*u+1) := by
  have i : Red M (4*q-2) (2*q-1) := par (by omega) (by omega) (by omega)
  have j : Red M (2*q-1) (4*u) := d (by omega) (by omega) (by omega)
  have l : Red M (4*u) (2*u) := par (by omega) (by omega) (by omega)
  have t : Red M (6*q-1) (4*q-1) := r (by omega) (by omega) (by omega)
  have w : Red M (6*q-1) (12*u+1) := d (by omega) (by omega) (by omega)
  exact ⟨.unir i (.unir j (.unir l (par (by omega) (by omega) (by omega)))),
    .unir (.vuelta t) (.unir w (d (by omega) (by omega) (by omega)))⟩

theorem mitad (h : u+1=8*a) (m : 9*u+1≤M) : Red M (9*u+1) (4*a-1) := by
  have i : Red M (9*u+1) (36*a-4) := par (by omega) (by omega) (by omega)
  have j : Red M (36*a-4) (18*a-2) := par (by omega) (by omega) (by omega)
  have l : Red M (18*a-2) (9*a-1) := par (by omega) (by omega) (by omega)
  have t : Red M (9*a-1) (6*a-1) := r (by omega) (by omega) (by omega)
  exact .unir i (.unir j (.unir l (.unir t (r (by omega) (by omega) (by omega)))))

theorem doble (f : FinImpar (a-1) z) (p : 0<a) : FinImpar (2*a-1) (3*z) := by
  obtain ⟨i,v,e,o,rfl⟩ := f
  refine ⟨i+1,v,?_,o,?_⟩
  · rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  rw [Nat.pow_succ',Nat.mul_assoc]

theorem v (h : 1<a) (p : a%2=1) (e : b=a/2) (m : a≤M)
    (f : FinImpar a z) (t : z%4=1) : Red M a b :=
  .baja (by omega) m (Or.inr (Or.inr (Or.inr ⟨h,p,e,z,f,t⟩)))

theorem cerrar (g : 1<a) (h : a%12=7) (f : FinImpar a z)
    (t : z%4=3) (e : 3*M+3<2*z) : Cerrada M a := by
  have b : Terminal a := (clase (by omega)).mpr (Or.inr ⟨Or.inr h,z,f,t⟩)
  exact (umbral b g f).mpr e

theorem barrera (g : 11≤q) (h : 8*(8*a-1)+1=3*q) (l : a%12=4)
    (f : FinImpar (a-1) z) (t : z%4=1) (b : 6*q-1≤M) (e : M+1<2*z) :
    ¬Red M (4*q-2) (4*q-1) := by
  have f1 := doble f (by omega)
  have f2 := doble f1 (by omega)
  have f3 := doble f2 (by omega)
  rw [show 2*(2*a)=4*a by omega] at f2
  rw [show 2*(2*(2*a))=8*a by omega] at f3
  have i := cerrar (M:=M) (by omega) (by omega) f1 (by omega) (by omega)
  have j := cerrar (M:=M) (by omega) (by omega) f3 (by omega) (by omega)
  obtain ⟨x,y⟩ := cinco g h b
  have w := mitad (u:=8*a-1) (a:=a) (M:=M) (by omega) (by omega)
  have k := v (b:=2*a-1) (by omega) (by omega) (by omega) (by omega : 4*a-1≤M) f2 (by omega)
  intro p
  have := distinta j i (.unir (.vuelta x) (.unir p (.unir y (.unir w k))))
  omega


theorem pronto (g : 11≤q) (h : 8*(8*a-1)+1=3*q) (p : 0<a)
    (f : FinImpar (a-1) z) (t : z%4=3) :
    Red (6*q-1) (4*q-2) (4*q-1) := by
  have f3 := doble (doble (doble f p) (by omega)) (by omega)
  rw [show 2*(2*(2*a))=8*a by omega] at f3
  obtain ⟨x,y⟩ := cinco g h (Nat.le_refl _)
  have w := mitad (u:=8*a-1) (a:=a) (M:=6*q-1) (by omega) (by omega)
  have k := v (b:=4*a-1) (by omega) (by omega) (by omega)
    (by omega : 8*a-1≤6*q-1) f3 (by omega)
  exact .unir (.unir x k) (.vuelta (.unir y w))

def indice (a : Nat) := (64*a-7)/3

theorem franja (h : a%9=1) :
    (indice a)%24=19 ∧ 8*(8*a-1)+1=3*indice a ∧ 6*indice a-1=128*a-15 := by
  unfold indice
  omega

theorem rapida (i : Nat) :
    let q := indice (36*i+19)
    q%24=19 ∧ ∀ M, Red M (4*q-2) (4*q-1) ↔ 6*q-1≤M := by
  let a := 36*i+19
  let q := indice a
  obtain ⟨p,h,_⟩ := franja (a:=a) (by unfold a; omega)
  have f : FinImpar (a-1) a := ⟨0,a,by unfold a; omega,by unfold a; omega,by simp⟩
  have t := pronto (by omega) h (by unfold a; omega) f (by unfold a; omega)
  refine ⟨p,fun M => ⟨fun j => ?_,fun l => PersistenciaTecho.ampliar l t⟩⟩
  have d := (LazoFuente.localiza (Or.inr (Or.inr p))).2.2.2.1
  exact d.2 M (4*indice a-2) (.vuelta j) (by omega)

def sitio (k i : Nat) := 64^k*(36*i+1)
def valor (k i : Nat) := 729^k*(36*i+1)

theorem parametros (k i : Nat) (h : 0<k) :
    sitio k i%36=28 ∧ valor k i%4=1 ∧ FinImpar (sitio k i-1) (valor k i) := by
  have l : 64^k%36=28 := by
    cases k with
    | zero => omega
    | succ k =>
      clear h
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have x : sitio k i%36=28 := by
    unfold sitio
    rw [Nat.mul_mod,l,show (36*i+1)%36=1 by omega]
  have j : 729^k%4=1 := by rw [Nat.pow_mod]; simp
  refine ⟨x,?_,6*k,36*i+1,?_,by omega,?_⟩
  · unfold valor
    rw [Nat.mul_mod,j,show (36*i+1)%4=1 by omega]
  · rw [Nat.pow_mul,show 2^6=64 by decide]
    change sitio k i-1+1=sitio k i
    omega
  · rw [Nat.pow_mul,show 3^6=729 by decide]
    rfl

theorem lenta (k i : Nat) (g : 0<k) :
    let q := indice (sitio k i)
    q%24=19 ∧ ∀ M, Red M (4*q-2) (4*q-1) → 2*valor k i-1≤M := by
  obtain ⟨l,t,f⟩ := parametros k i g
  obtain ⟨p,h,_⟩ := franja (a:=sitio k i) (by omega)
  have d := (LazoFuente.localiza (Or.inr (Or.inr p))).2.2.2.1
  refine ⟨p,fun M j => ?_⟩
  have b := d.2 _ _ (.vuelta j) (by omega)
  apply Classical.byContradiction
  intro e
  exact barrera (by omega) h (by omega) f t b (by omega) j

#print axioms cinco
#print axioms mitad
#print axioms barrera
#print axioms pronto
#print axioms rapida
#print axioms lenta
end DobleLazo
