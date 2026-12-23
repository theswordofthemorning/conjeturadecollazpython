import CodexBArbolLevantado

/- Codex B · Rango exacto en todas las filas positivas. El
   presupuesto w acota impares y deja libre el reloj T entero.
   Cada camino que gana en el centro representa a un visitante
   distinto en cada fila positiva. -/
namespace CodexBRangoAfin
open Finset Salidas Reinicios CodexBArbolLevantado CodexBBrechaRelativa
open CodexBMenorPaso CodexBOrdenTotalAfin
attribute [local irreducible] T iterar peso
variable {x y z u A w d e n j k : ℕ} {r : ℕ × ℕ}

def Precede (z w x A : ℕ) (r : ℕ × ℕ) := Nodo z w r.1 r.2 ∧
  (salto w r.1 r.2<A ∨ (salto w r.1 r.2=A ∧ r.1<x))

instance (z w x A : ℕ) (r : ℕ × ℕ) : Decidable (Precede z w x A r) := by
  unfold Precede Nodo;infer_instance

def lista (z w x A : ℕ) :=
  (range (A*z+1) ×ˢ range A).filter (Precede z w x A)

noncomputable def menores (z w X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter fun y=>0<y ∧ ∃ d, Nodo z w y d

theorem mem_lista : r∈lista z w x A ↔ Precede z w x A r := by
  rw [lista,mem_filter,mem_product,mem_range,mem_range]
  apply and_iff_right_of_imp
  intro h
  have t := inferior (ruta h.1)
  have p : salto w r.1 r.2≤A := by have := h.2;omega
  have v : 2^r.2≤salto w r.1 r.2 := Nat.le_mul_of_pos_right _ (by positivity)
  constructor
  · exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (by positivity : 0<3^w)).trans
      (t.trans (Nat.mul_le_mul_right _ p)))
  exact Nat.lt_two_pow_self.trans_le (v.trans p)

theorem mem_menores : y∈menores z w x ↔ y<x ∧ 0<y ∧ ∃ d, Nodo z w y d := by
  simp [menores]

theorem eleva_positivo (p : 0<n) (y d w : ℕ) : 0<eleva w n y d := by
  unfold eleva salto;positivity

theorem pasa (g : Vale w) (h : Ruta z w x A) (p : 0<n) (q : Nodo z w y d) :
    (y,d)∈lista z w x A ↔ eleva w n y d<x+A*n := by
  rw [mem_lista,Precede,and_iff_right q,eleva,orden g (ruta q) h p]

theorem rango (g : Vale w) (h : Ruta z w x A) (p : 0<n) :
    #(menores (z+3^w*n) w (x+A*n))=#(lista z w x A) := by
  symm
  apply card_bij (fun r _=>eleva w n r.1 r.2)
  · intro r b
    have q := (mem_lista.mp b).1
    exact mem_menores.mpr ⟨(pasa g h p q).mp b,eleva_positivo p _ _ _,_,(sube q n).1⟩
  · intro r b t l f
    obtain ⟨u,v⟩ := inyectiva g p (mem_lista.mp b).1 (mem_lista.mp l).1 f
    exact Prod.ext u v
  intro u b
  obtain ⟨l,_,d,q⟩ := mem_menores.mp b
  obtain ⟨y,v,rfl⟩ := baja q
  exact ⟨(y,d),(pasa g h p v).mpr l,rfl⟩

theorem original (g : Vale (peso j x+u)) (p : 0<n) :
    #(menores (iterar j (x+2^j*3^u*n)) (peso j x+u) (x+2^j*3^u*n))=
    #(lista (iterar j x) (peso j x+u) x (2^j*3^u)) := by
  have e : iterar j (x+2^j*3^u*n)=iterar j x+3^(peso j x+u)*n := by
    rw [mul_assoc,(alzar _ _ _).1,pow_add,mul_assoc]
  rw [e]
  exact rango g ⟨j,rfl,by omega,by rw [Nat.add_sub_cancel_left]⟩ p

theorem leyes (g : Vale w) (h : Ruta z w x A) (p : 0<n) (q : 0<k) :
    #(menores (z+3^w*n) w (x+A*n))=#(menores (z+3^w*k) w (x+A*k)) :=
  (rango g h p).trans (rango g h q).symm

end CodexBRangoAfin
#print axioms CodexBRangoAfin.mem_lista
#print axioms CodexBRangoAfin.pasa
#print axioms CodexBRangoAfin.rango
#print axioms CodexBRangoAfin.original
#print axioms CodexBRangoAfin.leyes

