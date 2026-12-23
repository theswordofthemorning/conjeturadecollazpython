import CodexBListaDeV

/- Codex B · Probar todas las filas a la vez. Cada línea significa
   c + m*t con el mismo parámetro t. Las desigualdades son suficientes
   para todo t natural, no ensayos en unos pocos puntos. -/
namespace CodexBBrazosAfines
open IgualdadIdentitaria CodexBPrimeraV CodexBUnionDeV CodexBVertice
structure Linea where
  c : ℕ
  m : ℕ
deriving DecidableEq, Repr

def num (x : Linea) (t : ℕ) := x.c+x.m*t
def Menor (x y : Linea) := x.c<y.c ∧ x.m≤y.m
instance (x y : Linea) : Decidable (Menor x y) := by unfold Menor;infer_instance

def av (x : Linea) : Linea :=
  if x.c%2=0 then ⟨x.c/2,x.m/2⟩ else ⟨3*x.c+1,3*x.m⟩

def Paso (x y : Linea) := x.m%2=0 ∧ (Menor x y ∨ Menor y x)
instance (x y : Linea) : Decidable (Paso x y) := by unfold Paso;infer_instance

def prueba (y a : Linea) : ℕ → Linea → Bool
  | 0,x=> decide (Paso x y ∧ x=a ∧ av x=y)
  | n+1,x=> decide (Paso x y) && prueba y a n (av x)

def sube (o : Linea) : ℕ → Linea → Bool
  | 0,_=> true
  | n+1,x=> decide (x.m%2=0 ∧ Menor o (av x)) && sube o n (av x)

variable {x y v w a b o : Linea} {n d t : ℕ}

theorem menor (p : Menor x y) (t : ℕ) : num x t<num y t :=
  Nat.add_lt_add_of_lt_of_le p.1 (Nat.mul_le_mul_right _ p.2)

theorem mueve (p : x.m%2=0) (t : ℕ) : paso (num x t)=num (av x) t := by
  have e : x.m*t=2*(x.m/2*t) := by rw [←mul_assoc,show 2*(x.m/2)=x.m by omega]
  unfold av
  split
  · rw [num,paso_par (by omega),e]
    change (x.c+2*(x.m/2*t))/2=x.c/2+x.m/2*t
    omega
  rw [num,paso_impar (by omega)]
  change 3*(x.c+x.m*t)+1=3*x.c+1+3*x.m*t
  ring

theorem aparta (p : Paso x y) (t : ℕ) : num x t≠num y t :=
  p.2.elim (fun l=>(menor l t).ne) (fun l=>(menor l t).ne')

theorem inicio (x : ℕ) (n : ℕ) : camino (n+1) x=camino n (paso x) := by
  rw [Nat.add_comm,camino_suma];rfl

theorem brazo (p : prueba y a n x=true) (t : ℕ) :
    Brazo (num y t) (num a t) (num x t) n := by
  induction n generalizing x with
  | zero =>
    simp only [prueba,decide_eq_true_eq] at p
    obtain ⟨s,rfl,h⟩ := p
    refine ⟨rfl,by rw [mueve s.1,h],?_⟩
    intro i e
    rw [Nat.eq_zero_of_le_zero e]
    exact aparta s t
  | succ n ih =>
    simp only [prueba,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨e,g,r⟩ := ih p.2
    refine ⟨by rw [inicio,mueve p.1.1,e],g,?_⟩
    rintro (_|i) l
    · exact aparta p.1 t
    rw [inicio,mueve p.1.1]
    exact r i (by omega)

theorem crece (p : sube o n x=true) (t : ℕ) :
    ∀ i, 0 < i → i≤n → num o t<camino i (num x t) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    simp only [sube,Bool.and_eq_true,decide_eq_true_eq] at p
    rintro (_|i) l u
    · omega
    rw [inicio,mueve p.1.1]
    cases i with
    | zero => exact menor p.1.2 t
    | succ k => exact ih p.2 _ (by omega) (by omega)

theorem une (p : prueba v a n x=true) (q : prueba v b d y=true)
    (e : Menor a b ∨ Menor b a) (s : v.c%6=4 ∧ v.m%6=0) (t : ℕ) :
    Junta (num x t) (num y t) (num v t) ∧
    Unico (num x t) (num y t) (n+1) (d+1) := by
  have f : EsV (num v t) := by
    rw [EsV,num,Nat.add_mod,Nat.mul_mod,s.1,s.2]
    simp
  have g := brazo p t
  have h := brazo q t
  have l := CodexBPrimeraV.primera g h
    (e.elim (fun r=>(menor r t).ne) (fun r=>(menor r t).ne'))
  exact ⟨CodexBUnionDeV.primera f (extremo g) (extremo h) l,l⟩

end CodexBBrazosAfines
#print axioms CodexBBrazosAfines.mueve
#print axioms CodexBBrazosAfines.brazo
#print axioms CodexBBrazosAfines.crece
#print axioms CodexBBrazosAfines.une
