import CodexBVisita
import CodexBColaEntera

/- Codex B · Un reloj del origen y otro libre para el socio.
   En un mismo evento se incluye cualquier error al truncar el
   reloj del socio, para todas las fechas del origen a la vez. -/
namespace CodexBRelojSinCota
open Salidas (iterar sumar)
open UnSigno (visita)
open scoped Classical
attribute [local irreducible] Salidas.T iterar
variable {x y z j d m i n R K : ℕ}

def vista (x j : ℕ) := visita x (iterar j x)
def breve (K x j : ℕ) := ∃ y, 0<y ∧ y<x ∧ ∃ d≤K, iterar d y=iterar j x
def perdida (K x : ℕ) := ∃ j≤K, vista x j ∧ ¬breve K x j
def corta (K x j : ℕ) := breve K x (min j K)
def fallo (K x : ℕ) := vista x≠corta K x

theorem sufijo (p : vista x j) (l : j≤n) : vista x n := by
  obtain ⟨y,a,b,d,g⟩ := p
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨y,a,b,d+m,by rw [sumar,g,sumar]⟩

theorem verdadera (p : breve K x j) : vista x j := by
  obtain ⟨y,a,b,d,_,g⟩ := p
  exact ⟨y,a,b,d,g⟩

theorem una_direccion (p : corta K x j) : vista x j :=
  sufijo (verdadera p) (min_le_left j K)

theorem fin (l : 0<x) (g : iterar K x<x) : breve K x K :=
  ⟨_,BasesPadres.positivo _ _ l,g,0,Nat.zero_le _,by simp [iterar]⟩

theorem donde (l : 0<x) (g : iterar K x<x) (f : fallo K x) : perdida K x := by
  by_contra h
  apply f
  funext j
  apply propext
  refine ⟨fun p=>?_,una_direccion⟩
  rw [corta]
  rcases le_total j K with a|a
  · rw [min_eq_left a]
    exact of_not_not (fun b=>h ⟨j,a,p,b⟩)
  rw [min_eq_right a]
  exact fin l g

theorem distingue {u v : ℕ} (lx : 0<x) (ly : 0<y) (a : u≤K) (b : v≤K)
    (p : ¬breve K x u) (q : ¬breve K y v) (e : iterar u x=iterar v y) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (q ⟨x,lx,h,u,a,e⟩).elim
  · exact h
  exact (p ⟨y,ly,h,v,b,e.symm⟩).elim

theorem visitante (v : vista x j) (b : ¬breve K x j) :
    ∃ y d, 0<y ∧ y<x ∧ K<d ∧ iterar d y=iterar j x ∧
      ∀ i, 0 < i → i≤d → x≤iterar i y := by
  have p : ∃ d, ∃ y, 0<y ∧ y<x ∧ iterar d y=iterar j x := by
    obtain ⟨y,a,c,d,e⟩ := v
    exact ⟨d,y,a,c,e⟩
  let d := Nat.find p
  obtain ⟨y,a,c,e⟩ := Nat.find_spec p
  refine ⟨y,d,a,c,lt_of_not_ge (fun l=>b ⟨y,a,c,d,l,e⟩),e,?_⟩
  intro i h l
  by_contra! g
  apply Nat.find_min p (show d-i<d by omega)
  exact ⟨_,BasesPadres.positivo _ _ a,g,by rw [←sumar,Nat.add_sub_of_le l];exact e⟩

end CodexBRelojSinCota
#print axioms CodexBRelojSinCota.una_direccion
#print axioms CodexBRelojSinCota.donde
#print axioms CodexBRelojSinCota.distingue
#print axioms CodexBRelojSinCota.visitante
