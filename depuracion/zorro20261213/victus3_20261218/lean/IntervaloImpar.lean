import AdelantoImpar

/-! Un intervalo de fechas del atajo con el mismo adelanto mínimo de impares.
El extremo de la derecha certifica exclusiones y el izquierdo las igualdades. -/
namespace IntervaloImpar
open Salidas Reinicios FechaImpar AdelantoImpar
set_option maxHeartbeats 2200000

abbrev M : Nat := 589824

def Minimo (n h d : Nat) :=
  ∀ m j, m<n → iterar j m=iterar h n → peso h n+d ≤ peso j m

def Cumple (n h d : Nat) :=
  ∃ m j, 0<m ∧ m<n ∧ iterar j m=iterar h n ∧ peso j m=peso h n+d

structure Tramo where
  iz : Nat
  de : Nat
  d : Nat
  z : Soporte
  l : Nat
  m : Nat
  m' : Nat

def piso (a h d : Nat) (z : Soporte) : Bool :=
  let b := M/2^h
  decide (M=2^h*b) && probar z 34 (peso h a+d) a M
    (iterar h a) (3^peso h a*b) 0 1

def testigo (a h d p t l m : Nat) : Bool :=
  let n := a+M*t
  let v := 2^(16-h)
  let b := M*p/2^h
  decide (M*p=2^h*b ∧ 0<m ∧ m<n ∧ 2^l*v≤M*p ∧
    iterar l m = iterar h n ∧ peso l m=peso h n+d ∧
    3^peso l m*v=3^peso h n*b)

def verificar (a : Nat) (f : Tramo) : Bool :=
  decide (f.iz≤f.de ∧ f.z.r<f.z.p ∧ f.z.s<f.z.p) &&
    piso a f.de f.d f.z &&
    testigo a f.iz f.d f.z.p f.z.r f.l f.m &&
    testigo a f.iz f.d f.z.p f.z.s f.l f.m'

variable {n m j l a d h h' t p r : Nat} {z : Soporte}

theorem necesario (h0 : piso a h d z=true) (menor : m<a+M*t)
    (e : iterar j m=iterar h (a+M*t))
    (c : peso j m≤peso h (a+M*t)+d) :
    peso j m=peso h (a+M*t)+d ∧ Admitido z t := by
  simp only [piso,Bool.and_eq_true,decide_eq_true_eq] at h0
  have eq := alzar h a (M/2^h*t)
  rw [← Nat.mul_assoc (2^h), ← h0.1, ← Nat.mul_assoc (3^_)] at eq
  rw [eq.1] at e
  rw [eq.2] at c ⊢
  have u := correcto z 34 h0.2 menor c e
  simpa using u

theorem suficiente (h0 : testigo a h d p r l m=true) (rt : t%p=r) :
    Cumple (a+M*t) h d := by
  simp only [testigo,decide_eq_true_eq] at h0
  obtain ⟨mult,pos,mn,mm,e,peso1,coef⟩ := h0
  let k := t/p
  have t1 : t=r+p*k := by
    unfold k
    rw [← rt,Nat.mod_add_div]
  have eq := alzar h (a+M*r) (M*p/2^h*k)
  rw [← Nat.mul_assoc (2^h), ← mult, ← Nat.mul_assoc (3^_), ← coef] at eq
  have vis := alzar l m (2^(16-h)*k)
  rw [← Nat.mul_assoc (2^l), ← Nat.mul_assoc (3^_),e,peso1] at vis
  rw [t1,Nat.mul_add M, ← Nat.add_assoc, ← Nat.mul_assoc M p k]
  refine ⟨m+2^l*2^(16-h)*k,l,by omega,?_,?_,by rw [vis.2,eq.2]⟩
  · have := Nat.mul_le_mul_right k mm
    omega
  rw [eq.1,vis.1,peso1]

theorem prolongar (eq : iterar j m=iterar h n) (u : h≤h') :
    ∃ j', iterar j' m=iterar h' n ∧
      peso j' m+peso h n=peso j m+peso h' n := by
  refine ⟨j+(h'-h),?_,?_⟩
  · rw [sumar,eq,← sumar,Nat.add_sub_of_le u]
  have c := junta h (h'-h) n
  rw [Nat.add_sub_of_le u] at c
  rw [junta,eq]
  omega

theorem caracterizacion {f : Tramo} (ok : verificar a f=true)
    (iz : f.iz≤h) (de : h≤f.de) (v : Nat) :
    Minimo (a+M*v) h f.d ∧ (Cumple (a+M*v) h f.d ↔ Admitido f.z v) := by
  simp only [verificar,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,piso1⟩,t1⟩,t2⟩ := ok
  constructor
  · intro m j menor e
    obtain ⟨j',e',w⟩ := prolongar e de
    by_cases c : peso j' m≤peso f.de (a+M*v)+f.d
    · have := (necesario piso1 menor e' c).1
      omega
    omega
  constructor
  · rintro ⟨m,j,_,menor,e,w⟩
    obtain ⟨j',e',w'⟩ := prolongar e de
    exact (necesario piso1 menor e' (by omega)).2
  intro hv
  have u : Cumple (a+M*v) f.iz f.d := by
    rcases hv with hr|hs
    · exact suficiente t1 hr
    exact suficiente t2 hs
  obtain ⟨m,j,pos,menor,e,w⟩ := u
  obtain ⟨j',e',w'⟩ := prolongar e iz
  exact ⟨m,j',pos,menor,e',by omega⟩

theorem existe {f : Tramo} (ok : verificar a f=true)
    (iz : f.iz≤h) (de : h≤f.de) :
    ∃ t, Cumple (a+M*t) h f.d := by
  apply Exists.intro f.z.r
  apply (caracterizacion ok iz de _).2.mpr
  simp only [verificar,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Or.inl (Nat.mod_eq_of_lt ok.1.1.1.2.1)

end IntervaloImpar
#print axioms IntervaloImpar.necesario
#print axioms IntervaloImpar.suficiente
#print axioms IntervaloImpar.caracterizacion
#print axioms IntervaloImpar.existe
