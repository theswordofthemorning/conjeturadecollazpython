/- Ratas, Zorras y Leonas. Una fila de la tabla (k,c) significa que el
   sitio de mayor peso es 3^k veces el de menor peso más c. Basta certificar
   las filas con k,c positivos. K o C igual a cero deja libre esa coordenada. -/
namespace Cajas

structure Caja where
  K : Nat
  C : Nat

def dentro (b : Caja) (k c : Nat) : Bool :=
  (b.K == 0 || k ≤ b.K) && (b.C == 0 || c ≤ b.C)

def acotado (b : Caja) (x y p q : Nat) : Prop :=
  ∀ k c : Nat, 0 < k → q = p+k → y = 3^k*x+c → dentro b k c = true

/-- Historia de dos trayectorias a reloj común. Se cuenta el número de impares
    de cada lado y se descartan las entradas 00. Los extremos pueden cambiar
    de orden y los pesos iniciales son cero. -/
inductive Historia (b : Caja) : Nat → Nat → Nat → Nat → Prop where
  | inicio (x y : Nat) : Historia b x y 0 0
  | sigue {x y p q u v a e : Nat} (previa : Historia b x y p q)
      (izq : (a=0 ∧ 2*u=x) ∨ (a=1 ∧ 2*u=3*x+1))
      (der : (e=0 ∧ 2*v=y) ∨ (e=1 ∧ 2*v=3*y+1))
      (libre : 0 < a+e)
      (cota : acotado b u v (p+a) (q+e))
      (otra : acotado b v u (q+e) (p+a)) :
      Historia b u v (p+a) (q+e)

theorem simetria {b x y p q} (h : Historia b x y p q) : Historia b y x q p := by
  induction h with
  | inicio => exact .inicio _ _
  | sigue _ i d l c o ih => exact .sigue ih d i (by omega) o c

theorem tope {b x y p q} (h : Historia b x y p q) : acotado b x y p q := by
  cases h with
  | inicio => intro k c hk hq; omega
  | sigue _ _ _ _ c _ => exact c

theorem unidad {b x y p q} (h : Historia b x y p q) (hq : 0<q) : y%3 ≠ 0 := by
  induction h with
  | inicio => omega
  | sigue _ _ d _ _ _ ih =>
    rcases d with ⟨rfl,r⟩ | ⟨rfl,r⟩
    · have t := ih hq
      omega
    · omega

inductive Tabla where
  | fin
  | nodo (k c : Nat) (izq der : Tabla)

def esta : Tabla → Nat → Nat → Bool
  | .fin,_,_ => false
  | .nodo j d i r,k,c =>
    if k == j && c == d then true
    else if k < j || (k == j && c < d) then esta i k c else esta r k c

def cubre (b : Caja) (t : Tabla) (k c : Nat) : Bool :=
  !(dentro b k c) || c%3 == 0 || esta t k c

def revisa (b : Caja) (t : Tabla) (k c : Nat) : Bool :=
  0 < k && 0 < c && cubre b t (k+1) (2*c+3^k) &&
  (c%3 != 2 || (1 < k && cubre b t (k-1) ((2*c-1)/3) &&
    cubre b t k ((2*c+3^k-1)/3)))

def todos (b : Caja) (t : Tabla) : Tabla → Bool
  | .fin => true
  | .nodo k c i r => revisa b t k c && todos b t i && todos b t r

theorem lee {b t l k c} (h : todos b t l = true) (he : esta l k c = true) :
    revisa b t k c = true := by
  induction l with
  | fin => contradiction
  | nodo j d i r hi hr =>
    simp only [todos, Bool.and_eq_true] at h
    simp only [esta] at he
    split at he
    · rename_i eq
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      rw [eq.1,eq.2]
      exact h.1.1
    · split at he
      · exact hi h.1.2 he
      · exact hr h.2 he

theorem miembro {b x y p q k c t} (h : Historia b x y p q)
    (hk : 0 < k) (e : q=p+k) (r : y=3^k*x+c) (g : cubre b t k c = true) :
    esta t k c = true := by
  have d := tope h k c hk e r
  have u := unidad h (by omega)
  have a : (3^k*x)%3=0 := by
    cases k with
    | zero => omega
    | succ j => rw [Nat.pow_succ, Nat.mul_comm (3^j) 3, Nat.mul_assoc]; omega
  have z : c%3 ≠ 0 := by omega
  simpa [cubre, d, z] using g

theorem barrera {b t} (hc : todos b t t = true)
    {x y p q} (h : Historia b x y p q) :
    ∀ k c, q=p+k → y=3^k*x+c → esta t k c ≠ true := by
  induction h with
  | inicio =>
    intro k c eq _ he
    have h := lee hc he
    simp only [revisa, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  | @sigue x y p q u v a e pre i d l _ _ ih =>
    intro k c eq r he
    have z := lee hc he
    simp only [revisa, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      bne_iff_ne] at z
    obtain ⟨⟨⟨hk,hc'⟩,baja⟩,otros⟩ := z
    have aux : 2*v=3^k*(2*u)+2*c := by
      rw [r,Nat.mul_add, Nat.mul_left_comm (3^k)]
    rcases i with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ <;> rcases d with ⟨rfl,hd⟩ | ⟨rfl,hd⟩
    · omega
    · rw [hi] at aux
      have tro : (3^k*x)%3 = 0 := by
        cases k with
        | zero => omega
        | succ m => rw [Nat.pow_succ, Nat.mul_comm (3^m) 3, Nat.mul_assoc]; omega
      obtain ⟨kk',gl⟩ := (otros.resolve_left (by omega)).1
      have kk : 0 < k-1 := by omega
      have re : y=3^(k-1)*x+(2*c-1)/3 := by
        have po : 3^k*x=3*(3^(k-1)*x) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 3, ← Nat.pow_succ, show (k-1).succ = k by omega]
        omega
      exact ih _ _ (by omega) re (miembro pre kk (by omega) re gl)
    · rw [hi, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ] at aux
      have re : y=3^k.succ*x+(2*c+3^k) := by omega
      exact ih _ _ (by omega) re (miembro pre (by omega) (by omega) re baja)
    · rw [hi, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (3^k)] at aux
      have tro : 3^k%3 = 0 := by
        cases k with
        | zero => omega
        | succ m => rw [Nat.pow_succ]; omega
      have gl := (otros.resolve_left (by omega)).2
      have re : y=3^k*x+((2*c+3^k)-1)/3 := by
        have hu : 3*y+1=3*(3^k*x)+2*c+3^k := by omega
        have lineal (y a u v : Nat) (hl : 3*y+1=3*a+2*u+v) : y=a+(2*u+v-1)/3 := by omega
        exact lineal y (3^k*x) c (3^k) hu
      exact ih _ _ (by omega) re (miembro pre hk (by omega) re gl)

def paso (x u a : Nat) : Prop :=
    (a=0 ∧ 2*u=x) ∨ (a=1 ∧ 2*u=3*x+1)

def sinFusion (b : Caja) : Prop :=
  ∀ {x y p q z a e}, Historia b x y p q → x ≠ y →
    paso x z a → paso y z e → p+a = q+e → False

theorem niegaFusion {b t} (hc : todos b t t = true) (ht : esta t 1 1 = true) :
    sinFusion b := by
  intro x y p q z a e h dif iz der eq
  rcases iz with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases der with ⟨rfl,d⟩ | ⟨rfl,d⟩
  · omega
  · exact barrera hc (simetria h) 1 1 (by omega) (by omega) ht
  · exact barrera hc h 1 1 (by omega) (by omega) ht
  · omega

def consecutivos (x y p q : Nat) : Prop := p=q ∧ (x=y+1 ∨ y=x+1)

/-- En la caja pequeña, todo regreso a vecinos con pesos iguales procede
    de otro par de vecinos con pesos iguales dos pasos antes. -/
def soloCorto (b : Caja) : Prop :=
  ∀ {x y p q u v w z a e i j}, Historia b x y p q →
    paso x u a → paso y v e → 0 < a+e →
    paso u w i → paso v z j → 0 < i+j →
    consecutivos w z (p+a+i) (q+e+j) → consecutivos x y p q

theorem antes {b t} (hc : todos b t t = true) (ht : esta t 2 1 = true)
    {x y p q u v a e} (h : Historia b x y p q)
    (i : paso x u a) (d : paso y v e) (l : 0 < a+e)
    (g : q+e = p+a+1) (f : v+1 = 3*u) : consecutivos x y p q := by
  unfold consecutivos
  rcases i with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ <;> rcases d with ⟨rfl,hd⟩ | ⟨rfl,hd⟩
  · omega
  · omega
  · exact False.elim (barrera hc h 2 1 (by omega) (by omega) ht)
  · have s := unidad h (by omega)
    omega

theorem corto {b t} (hc : todos b t t = true) (ht : esta t 2 1 = true) :
    soloCorto b := by
  intro x y p q u v w z a e i j h f g l a1 a2 l2 eq
  unfold consecutivos at eq
  have un : 0 < p+a → u%3 ≠ 0 := by
    rcases f with ⟨rfl,f⟩ | ⟨rfl,f⟩
    · intro r
      have m := unidad (simetria h) (by omega)
      omega
    · omega
  have vn : 0 < q+e → v%3 ≠ 0 := by
    rcases g with ⟨rfl,g⟩ | ⟨rfl,g⟩
    · intro r
      have m := unidad h (by omega)
      omega
    · omega
  rcases a1 with ⟨rfl,h1⟩ | ⟨rfl,h1⟩ <;> rcases a2 with ⟨rfl,h2⟩ | ⟨rfl,h2⟩
  · omega
  · have r := antes hc ht (simetria h) g f (by omega) (by omega) (by omega)
    unfold consecutivos at *
    omega
  · exact antes hc ht h f g l (by omega) (by omega)
  · omega

#print axioms barrera
#print axioms niegaFusion
#print axioms corto
end Cajas
