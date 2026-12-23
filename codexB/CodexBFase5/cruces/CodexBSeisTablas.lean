import CodexBSeisCantidades

/- Codex B · Seis es el mínimo de tablas de sí o no por cambio
   de índice. En esta regla la clase exacta es el peso a 16. -/
namespace CodexBSeisTablas
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (dentro)
open CodexBCincoPuertas (ancho)
open CodexBVeintisieteBits (tacha cambia exacto)
open CodexBCuentaDeSalidas (sale)
open CodexBSeisCantidades (total distinto por_padre)
open Finset
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {r s d i j k : ℕ}

def representante (i : Fin 6) : ℕ := ![91,27,639,871,12135,65535] i
theorem representa (i : Fin 6) : Padre (representante i) ∧ peso 16 (representante i)=11+i.val := by
  fin_cases i <;> unfold Padre <;> decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxRecDepth 4000

theorem reduce (h : Padre r) (i : ℕ) : tacha r i ↔ tacha r (i%2^27) := by
  have u := (exacto h).mpr (dvd_mul_right (2^27) (i/2^27)) (i%2^27)
  rw [Nat.mod_add_div] at u
  exact u.symm

def igual (r s d : ℕ) := ∀ i, tacha r i ↔ tacha s (i+d)

theorem masa (_p : Padre r) (q : Padre s) (e : igual r s d) :
    #(sale r)= #(sale s) := by
  apply card_bij fun t _=>(t+d)%2^27
  · intro i h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      (reduce q _).mp ((e i).mp (mem_filter.mp h).2)⟩
  · intro i h j g a
    have c := mem_range.mp (mem_filter.mp h).1
    have b := mem_range.mp (mem_filter.mp g).1
    omega
  intro j h
  have c := mem_range.mp (mem_filter.mp h).1
  let i := (j+2^27-d%2^27)%2^27
  have u : (i+d)%2^27=j := by unfold i;omega
  have a : tacha s ((i+d)%2^27) := by rw [u];exact (mem_filter.mp h).2
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
    (e i).mpr ((reduce q _).mpr a)⟩,u⟩

theorem exacta (p : Padre r) (q : Padre s) :
    (∃ d, igual r s d) ↔ peso 16 r=peso 16 s := by
  constructor
  · rintro ⟨d,e⟩
    have z := masa p q e
    rw [por_padre p,por_padre q] at z
    obtain ⟨a,b⟩ := ancho (dentro p 0)
    obtain ⟨c,f⟩ := ancho (dentro q 0)
    exact distinto a b c f z
  intro w
  obtain ⟨d,_,e⟩ := cambia p q w
  exact ⟨d,e⟩

def usa (f : ℕ → Prop) (r i : ℕ) := ∀ t, tacha r t ↔ f (t+i)

theorem comparte {f : ℕ → Prop} (p : Padre r) (q : Padre s) (a : usa f r i)
    (b : usa f s j) (g : j ≤ i) : peso 16 r=peso 16 s := by
  apply (exacta p q).mp
  refine ⟨i-j,fun t=>?_⟩
  rw [a,b,show t+(i-j)+j=t+i by omega]

def cabe (k : ℕ) := ∃ f : Fin k → ℕ → Prop, ∀ r, Padre r → ∃ m i, usa (f m) r i

theorem inferior (h : cabe k) : 6≤k := by
  obtain ⟨f,v⟩ := h
  have a (i : Fin 6) := v _ (representa i).1
  choose m d l using a
  have u : Function.Injective m := by
    intro i j e
    have t := l i
    rw [e] at t
    obtain ⟨p,b⟩ := representa i
    obtain ⟨q,c⟩ := representa j
    have w : peso 16 (representante i)=peso 16 (representante j) := by
      rcases Nat.le_total (d j) (d i) with n|n
      · exact comparte p q t (l j) n
      exact (comparte q p (l j) t n).symm
    rw [b,c] at w
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective m u

theorem superior : cabe 6 := by
  refine ⟨fun i=>tacha (representante i),fun r p=>?_⟩
  obtain ⟨a,b⟩ := ancho (dentro p 0)
  let i : Fin 6 := ⟨peso 16 r-11,by omega⟩
  obtain ⟨q,w⟩ := representa i
  exact ⟨i,(exacta p q).mpr (by rw [w];unfold i;dsimp;omega)⟩

theorem minimo : IsLeast {k : ℕ | cabe k} 6 := ⟨superior,fun _ h=>inferior h⟩

end CodexBSeisTablas
#print axioms CodexBSeisTablas.masa
#print axioms CodexBSeisTablas.exacta
#print axioms CodexBSeisTablas.minimo
