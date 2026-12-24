import CodexBUnSoloParDePrefijosBasta

/- Codex B · R629 · Avocetas. Una lista de saltos mide la paridad de las excepciones en todos los vértices. El orden de los saltos es libre. -/
namespace CodexBAvocetasDiferencias
abbrev Fila := ℕ → Bool

def dif (s : ℕ) (f : Fila) : Fila := fun i => f (i+s) ^^ f i

def cadena : List ℕ → Fila → Fila
  | [], f => f
  | s :: l, f => cadena l (dif s f)

def Nula (l : List ℕ) (f : Fila) (N : ℕ) :=
  ∀ i, i + l.sum < N → cadena l f i = false

def Positiva (l : List ℕ) := ∀ s ∈ l, 0 < s

def por (X : ℕ) (l : List ℕ) := l.map (X * ·)

variable {a b i X N : ℕ} {l r : List ℕ} {f g : Fila}

theorem nula_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem cruza (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  simp only [Bool.xor_comm, Bool.xor_left_comm]

theorem conmutan (a b : ℕ) (f : Fila) : dif a (dif b f) = dif b (dif a f) := by
  funext i
  unfold dif
  rw [add_right_comm i a b, cruza]

theorem pasa (l : List ℕ) (a : ℕ) (f : Fila) : cadena l (dif a f) = dif a (cadena l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l h => rw [cadena, conmutan, h, cadena]

theorem componen (l r : List ℕ) (f : Fila) :
    cadena (l ++ r) f = cadena r (cadena l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l h => rw [List.cons_append, cadena, h, cadena]

theorem permutan (l r : List ℕ) (f : Fila) :
    cadena l (cadena r f) = cadena r (cadena l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l h => rw [cadena, ←pasa, h, cadena]

theorem coincide (h : ∀ i<N, f i = g i) (t : i+l.sum<N) :
    cadena l f i = cadena l g i := by
  induction l generalizing f g N with
  | nil => simp only [List.sum_nil, Nat.add_zero] at t; exact h _ t
  | cons b l ih =>
    rw [List.sum_cons] at t
    refine ih (N:=N-b) (f:=dif b f) (g:=dif b g) (fun j hj=>?_) (by omega)
    unfold dif
    rw [h _ (by omega),h _ (by omega)]

theorem alarga (h : Nula l f N) (r : List ℕ) : Nula (l ++ r) f N := by
  intro i u
  rw [componen]
  rw [List.sum_append] at u
  have z (p : List ℕ) : cadena p (fun _=>false) = fun _=>false := by
    induction p with
    | nil => rfl
    | cons a p ih => rw [cadena]; exact ih
  rw [coincide (g:=fun _=>false) (N:=N-l.sum) (fun j g=>h _ (by omega)) (by omega),z]

theorem contiene (u : a ∈ l)
    (h : Nula [a] f N) : Nula l f N := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp u
  intro i hi
  rw [List.sum_append,List.sum_cons] at hi
  rw [componen,cadena,←pasa]
  have z := alarga h (s++t) i
  rw [List.sum_append,List.sum_cons,List.sum_nil,List.sum_append] at z
  rw [componen,cadena,cadena,componen] at z
  exact z (by omega)

theorem suma_por (X : ℕ) (l : List ℕ) : (por X l).sum = X*l.sum := by
  induction l with
  | nil => simp [por]
  | cons a l h =>
    change (X*a::por X l).sum = _
    rw [List.sum_cons,h,List.sum_cons,mul_add]

theorem positiva_por (h : 0<X) (l0 : Positiva l) : Positiva (por X l) := by
  intro a u
  obtain ⟨s,v,rfl⟩ := List.mem_map.mp u
  exact Nat.mul_pos h (l0 s v)

end CodexBAvocetasDiferencias
#print axioms CodexBAvocetasDiferencias.nula_iff
#print axioms CodexBAvocetasDiferencias.cruza
#print axioms CodexBAvocetasDiferencias.conmutan
#print axioms CodexBAvocetasDiferencias.pasa
#print axioms CodexBAvocetasDiferencias.componen
#print axioms CodexBAvocetasDiferencias.permutan
#print axioms CodexBAvocetasDiferencias.coincide
#print axioms CodexBAvocetasDiferencias.alarga
#print axioms CodexBAvocetasDiferencias.contiene
#print axioms CodexBAvocetasDiferencias.suma_por
#print axioms CodexBAvocetasDiferencias.positiva_por
