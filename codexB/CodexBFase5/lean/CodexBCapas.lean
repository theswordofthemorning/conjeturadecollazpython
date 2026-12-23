import CodexBRelevo

/- Codex B · La longitud del bloque de igualdades está inscrita en
   cualquier representante. Las desigualdades usan enteros. -/
namespace CodexBCapas
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo CodexBRelevo
variable {x y z a b d i j h k v : ℕ}

def Salto (d x : ℕ) : Prop :=
  minimo (d+1) (iterar (d+1) x) < 2*minimo d (iterar (d+1) x)

def Marca (x : ℕ) : Prop := ∃ z, Representa x z ∧ z%2=1

theorem paridad (d z : ℕ) : bruto d z%2=z%2 := by
  have e (n : ℕ) : (3^n)%2=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [bruto,Nat.mul_mod,e,one_mul,Nat.mod_mod]

theorem salto (g : CodexBFijo.Gana x (d+1) z) : Salto d x ↔ z%2=1 := by
  have s := separa d z
  have f := primera d z
  rw [g.1] at f
  unfold Salto
  rw [←g.2]
  constructor
  · intro p
    by_contra! h
    rw [show z%2=0 by omega,mul_zero] at s
    omega
  · intro p
    have b := doble d (iterar (d+1) x)
    rw [←g.2] at b
    have a := paridad (d+1) z
    omega

theorem misma_paridad (f : Representa x y) (g : Representa x z) : y%2=z%2 := by
  obtain ⟨i,s⟩ := tardio f
  obtain ⟨j,t⟩ := tardio g
  have p := (s (i+j) (by omega)).2.trans (t (i+j) (by omega)).2.symm
  rw [←paridad (i+j) y,p,paridad]

theorem marca_iff (r : Representa x z) : Marca x ↔ z%2=1 := by
  constructor
  · rintro ⟨y,f,u⟩
    exact (misma_paridad f r).symm.trans u
  · exact fun u => ⟨z,r,u⟩

theorem detecta (hx : 0<x) : ∃ D, ∀ d≥D, Salto d x ↔ Marca x := by
  obtain ⟨z,_,r⟩ := representante hx
  obtain ⟨i,f⟩ := tardio r
  exact ⟨i,fun d hd => (salto (f (d+1) (by omega))).trans (marca_iff r).symm⟩

theorem mitad (r : Representa x (2*z)) : Representa (T x) z := by
  obtain ⟨⟨i,h⟩,g⟩ := r
  have e := siempre h (show i≤i+1 by omega)
  simp only [iterar,show T (2*z)=z by simp [T]] at e
  exact ⟨⟨i,e⟩,partir g⟩

theorem doble_iff (hx : 0<x) (nm : ¬Marca x) :
    Representa x (2*z) ↔ Representa (T x) z := by
  refine ⟨mitad,?_⟩
  intro g
  obtain ⟨D,s⟩ := detecta hx
  obtain ⟨i,t⟩ := tardio g
  apply fijo_optimo (a:=D+i+1)
  rintro (_ | d) hd
  · omega
  have f := t d (by omega)
  have u := doble d (iterar (d+1) x)
  have e : ¬Salto d x := mt (s d (by omega)).mp nm
  unfold Salto at e
  refine ⟨?_,?_⟩
  · rw [iterar,iterar,show T (2*z)=z by simp [T],f.1]
  · rw [par,f.2,←show iterar (d+1) x=iterar d (T x) by rfl]
    omega

/-- Se lee exactamente la primera marca, cualquiera que sea el empate. -/
theorem longitud (r : Representa x (2^k*z)) (o : z%2=1) :
    Representa (iterar k x) z ∧ Marca (iterar k x) ∧
    ∀ i<k, ¬Marca (iterar i x) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at r
    exact ⟨r,⟨z,r,o⟩,by omega⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at r
    obtain ⟨a,b,c⟩ := ih (mitad r)
    refine ⟨a,b,?_⟩
    rintro (_|i) hi
    · exact mt (marca_iff r).mp (by omega)
    · exact c i (by omega)

/-- Ninguna fase positiva tiene una cola futura sin marcas. -/
theorem proxima (hx : 0<x) :
    ∃ k, Marca (iterar k x) ∧ ∀ i<k, ¬Marca (iterar i x) := by
  obtain ⟨v,p,g⟩ := representante hx
  obtain ⟨k,z,e,_,o,_⟩ := quitar p g.2
  rw [e] at g
  exact ⟨k,(longitud g o).2⟩

/-- Si existe una entrada impar con menos precio, la otra no es óptima. -/
theorem otra (h : T y=T z) (p : bruto 1 y < bruto 1 z) (g : Optimo z) : False := by
  have u := menor 1 y
  change minimo 1 (T y) ≤ bruto 1 y at u
  rw [h] at u
  exact p.not_ge ((g 1).le.trans u)

theorem impedimento (g : Optimo (2*z)) : z%3≠2 := by
  intro u
  let a := (2*z-1)/3
  have o : a%2=1 := by unfold a;omega
  have h : 3*a+1=2*z := by unfold a;omega
  apply otra (y:=a) _ _ g
  · have e : T (2*z)=z := by simp [T]
    rw [e,T,ite_eq_right (by omega)]
    omega
  · rw [bruto,peso,peso,bruto,peso,peso,o,show 2*z%2=0 by omega]
    simp
    omega

/-- Tres o más pasos entre dos marcas obligan a que el ganador
    impar al final sea múltiplo de tres. k no incluye el paso inicial. -/
theorem trito (r : Representa (T x) (2^k*z)) :
    (1≤k → z%3≠2) ∧ (2≤k → z%3=0) := by
  have f (j : ℕ) (h : j≤k) : Optimo (2^j*z) := by
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le h
    have g := r.2
    rw [e,add_comm j u,pow_add,mul_assoc] at g
    clear r e h
    induction u with
    | zero => simpa using g
    | succ u ih =>
      rw [pow_succ',mul_assoc] at g
      exact ih (partir g)
  have p (h : 1≤k) : z%3≠2 := impedimento (by simpa using f 1 h)
  refine ⟨p,?_⟩
  intro h
  have g : Optimo (2*(2*z)) := by rw [←mul_assoc];exact f 2 h
  have q := impedimento g
  have t := p (by omega)
  omega

end CodexBCapas

#print axioms CodexBCapas.detecta
#print axioms CodexBCapas.doble_iff
#print axioms CodexBCapas.longitud
#print axioms CodexBCapas.proxima
#print axioms CodexBCapas.trito
