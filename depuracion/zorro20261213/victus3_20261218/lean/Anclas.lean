import Precio

/-! Visitantes fuertes en los nueve blancos de referencia.
Se permite la rama de impares consecutivos a la izquierda. -/
namespace Anclas
open Salidas Reinicios
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

/-- b / d es la ganancia mínima prohibida. -/
structure Sitio where
  y : Nat
  b : Nat
  d : Nat
  izquierda : Bool
  impares : Nat

def tabla : List Sitio :=
  [⟨5,99,100,true,1⟩,   ⟨16,297,100,false,1⟩,   ⟨49,891,100,false,1⟩,
   ⟨35,297,200,true,2⟩, ⟨106,891,200,false,2⟩,  ⟨319,2673,200,false,2⟩,
   ⟨53,891,400,true,3⟩, ⟨160,2673,400,false,3⟩, ⟨481,8019,400,false,3⟩]

def Admitida (s : Sitio) (j r : Nat) :=
  s.izquierda=true ∧ j=r ∧ j≤s.impares

def inspeccion (s : Sitio) : Nat → Nat → Nat → Nat → Bool
  | 0,x,_,_ => decide (x≤2)
  | l+1,x,j,r =>
    if x≤2 then true else
      (decide (x≠s.y) || decide (3^r*s.d < 2^j*s.b) ||
       (s.izquierda && j==r && decide (j≤s.impares))) &&
      inspeccion s l (T x) (j+1) (r+x%2)

def chequeo (s : Sitio) :=
  decide (2<s.y) && decide (s.y*s.d < 32*s.b) &&
  decide (0<s.d) && (List.range 32).all (fun x => inspeccion s 160 x 0 0)

theorem datos : tabla.all chequeo=true := by decide +kernel

theorem ciclo {x : Nat} (h : x≤2) (j : Nat) : iterar j x ≤ 2 := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih =>
    rw [iterar]
    exact ih (by unfold T; split <;> omega)

theorem correcto {s : Sitio} (y : 2<s.y) {l x j r : Nat}
    (a : inspeccion s l x j r=true) (k : Nat) (e : iterar k x=s.y)
    (g : 2^(j+k)*s.b ≤ 3^(r+peso k x)*s.d) :
    Admitida s (j+k) (r+peso k x) := by
  induction l generalizing x j r k with
  | zero =>
    simp [inspeccion] at a
    have := ciclo a k
    omega
  | succ l ih =>
    by_cases p : x≤2
    · have := ciclo p k
      omega
    simp only [inspeccion, if_neg p, Bool.and_eq_true] at a
    cases k with
    | zero =>
      simp [iterar] at e
      simp [peso] at g ⊢
      have b := a.1
      simp [e, Nat.not_lt.mpr g] at b
      exact ⟨b.1.1,b.1.2,b.2⟩
    | succ k =>
      rw [iterar] at e
      rw [peso,show j+(k+1)=j+1+k by omega,←Nat.add_assoc] at g ⊢
      exact ih a.2 k e g

theorem referencias {s : Sitio} (hs : s∈tabla)
    {x j : Nat} (e : iterar j x=s.y)
    (g : 2^j*s.b≤3^peso j x*s.d) : Admitida s j (peso j x) := by
  have a := List.all_eq_true.mp datos s hs
  simp only [chequeo, Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨⟨⟨u,v⟩,wd⟩,p⟩ := a
  have h := Precio.inferior j x
  rw [e] at h
  have baja : x<32 := by
    by_cases b : x<32
    · exact b
    have z : (2^j*s.b)*32 < (2^j*s.b)*32 := by
      calc
        _ ≤ (3^peso j x*s.d)*32 := Nat.mul_le_mul_right _ g
        _ ≤ (3^peso j x*s.d)*x := Nat.mul_le_mul_left _ (by omega)
        _ = (3^peso j x*x)*s.d := by ac_rfl
        _ ≤ (2^j*s.y)*s.d := Nat.mul_le_mul_right _ h
        _ = 2^j*(s.y*s.d) := by rw [Nat.mul_assoc]
        _ < 2^j*(32*s.b) := Nat.mul_lt_mul_of_pos_left v (Nat.pow_pos (by decide))
        _ = _ := by ac_rfl
    omega
  have r := List.all_eq_true.mp p x (List.mem_range.mpr baja)
  simpa using correcto u r j e (by simpa using g)

theorem aterriza {h z m : Nat}
    (p : 1≤h ∧ h≤3)
    (a : ∃ v : Nat, z=(if h=1 then 16 else if h=2 then 106 else 160)
                         + 2*3^(h+2)*v ∧
                      m=(if h=1 then 3 else 15)+3*2^(h+1)*v) :
    m%3=0 ∧ peso (h+1) m=h+1 ∧ iterar h m=(z-1)/3 ∧
    iterar (h+1) m=T z ∧ T z=z/2 := by
  obtain ⟨v,e,g⟩ := a
  subst z
  subst m
  rcases (show h=1 ∨ h=2 ∨ h=3 by omega) with rfl|rfl|rfl
  all_goals
    simp [peso, iterar, T]
    repeat' first | split | constructor
    all_goals omega

theorem agrega (a b n : Nat) : iterar (a+b) n=iterar b (iterar a n) := by
  induction a generalizing n with
  | zero => simp [iterar]
  | succ a ih => rw [Nat.succ_add,iterar,ih]; rfl

theorem ultimo (j m : Nat) : iterar (j+1) m=T (iterar j m) := by
  rw [agrega]
  rfl

/-- Ausencia en el centro y unicidad a la izquierda fijan el primer reloj.
Las dos hipótesis cuantifican sobre *todos* los tiempos de los visitantes. -/
theorem unica {n m t z h : Nat} (hz : iterar t n=z)
    (par : z%2=0) (alto : n<z/2) (pequeno : 0<m ∧ m<n)
    (llega : iterar (h+1) m=T z)
    (centro : ∀ w, 0<w → w<n → ∀ j, iterar j w≠z)
    (izq : ∀ w, 0<w → w<n → ∀ j, iterar j w=(z-1)/3 → w=m) :
    (∀ i, i≤t → ∀ w, 0<w → w<n → ∀ j, iterar j w≠iterar i n) ∧
    (0<m ∧ m<n ∧ iterar (h+1) m=iterar (t+1) n) ∧
    (∀ w, 0<w → w<n → ∀ j, iterar j w=iterar (t+1) n → w=m) := by
  have f : iterar (t+1) n = T z := by rw [ultimo,hz]
  refine ⟨?_,⟨pequeno.1,pequeno.2,llega.trans f.symm⟩,?_⟩
  · intro i hi w hw hw' j e
    apply centro w hw hw' (j+(t-i))
    rw [agrega,e,←agrega,Nat.add_sub_of_le hi,hz]
  · intro w hw hw' j e
    rw [f] at e
    cases j with
    | zero => simp [iterar,T,par] at e; omega
    | succ j =>
      rw [ultimo] at e
      have hne := centro w hw hw' j
      apply izq w hw hw' j
      simp only [T,par,if_true] at e
      split at e <;> omega

#print axioms unica
#print axioms datos
#print axioms correcto
#print axioms referencias
#print axioms aterriza
end Anclas
