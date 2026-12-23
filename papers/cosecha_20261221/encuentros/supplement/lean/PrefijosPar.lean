import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find

/- Caminos binarios por pesos acumulados, constantes una vez terminados.
   El cambio de alfabeto tiene inversa sobre cada prefijo de su imagen. -/
namespace PrefijosPar
open Set

abbrev Serie := ℕ → ℤ
def Binaria (x : Serie) := x 0 = 0 ∧ ∀ i, x (i+1) = x i ∨ x (i+1) = x i + 1
def Camino (n : ℕ) (x : Serie) := Binaria x ∧ ∀ i, n ≤ i → x i = x n
def Admitido (n : ℕ) (b x : Serie) := Camino n x ∧ ∀ i, i≤n → b i ≤ x i
def Comun (x y : Serie) (i : ℕ) := ∀ j, j ≤ i → x j=y j

structure Cambio (n : ℕ) where
  lee : Serie → Serie
  binario : ∀ x, Camino n x → Binaria (lee x)
  prefijo : ∀ x y, Camino n x → Camino n y → ∀ i, i≤n →
    (Comun x y i ↔ Comun (lee x) (lee y) i)

variable {n : ℕ} {x y : Serie}

theorem cotas (p : Binaria x) (j : ℕ) : 0 ≤ x j ∧ x j ≤ j := by
  induction j with
  | zero => simp [p.1]
  | succ j ih =>
    have e := p.2 j
    omega

def codigo (n : ℕ) (x : Serie) (j : Fin (n+1)) : Fin (n+1) :=
  ⟨(x j).toNat % (n+1), Nat.mod_lt _ (by omega)⟩

theorem inyecta (hx : Camino n x) (hy : Camino n y)
    (e : codigo n x = codigo n y) : x=y := by
  have p (i : ℕ) (h : i≤n) : x i = y i := by
    have a := congrArg Fin.val (congrFun e ⟨i,by omega⟩)
    change (x i).toNat % (n+1) = (y i).toNat % (n+1) at a
    have l := cotas hx.1 i
    have r := cotas hy.1 i
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at a
    omega
  funext i
  rcases Nat.le_total i n with h|h
  · exact p _ h
  · rw [hx.2 _ h,hy.2 _ h,p n le_rfl]

theorem finitos (n : ℕ) : {x : Serie | Camino n x}.Finite :=
  Set.Finite.of_injOn (f:=codigo n) (fun _ _ => Set.mem_univ _)
    (fun _ hx _ hy e => inyecta hx hy e) Set.finite_univ

def brecha (f : Cambio n) (g : ℤ) (x : Serie) (i : ℕ) :=
  g + x i - f.lee x i

structure Corte (f : Cambio n) (g : ℤ) (x : Serie) where
  a : ℕ
  v : ℕ
  h : ℤ
  orden : a≤v
  fin : v≤n
  primero : ∀ j, j<v → brecha f g x j ≠ 0
  empate : brecha f g x v = 0
  marca : brecha f g x a = h
  anterior : ∀ j, j<a → brecha f g x j < h
  maximo : ∀ j, j≤v → brecha f g x j ≤ h

theorem localiza (f : Cambio n) (g : ℤ) (x : Serie)
    (e : ∃ j, j≤n ∧ brecha f g x j=0) : Nonempty (Corte f g x) := by
  classical
  let v := Nat.find e
  have hv : v≤n ∧ brecha f g x v=0 := Nat.find_spec e
  have no (j : ℕ) (p : j<v) : brecha f g x j ≠ 0 :=
    fun t => Nat.find_min e p ⟨by omega,t⟩
  obtain ⟨m,hm,t⟩ := Finset.exists_max_image (Finset.range (v+1)) (brecha f g x)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let h := brecha f g x m
  have b (j : ℕ) (p : j≤v) : brecha f g x j ≤ h :=
    t _ (Finset.mem_range.mpr (by omega))
  have r : ∃ a, a≤v ∧ brecha f g x a=h :=
    ⟨m,Nat.le_of_lt_succ (Finset.mem_range.mp hm),rfl⟩
  let a := Nat.find r
  have u : a≤v ∧ brecha f g x a=h := Nat.find_spec r
  refine ⟨⟨a,v,h,u.1,hv.1,no,hv.2,u.2,?_,b⟩⟩
  intro j p
  have l : j≤v := by omega
  exact lt_of_le_of_ne (b j l) (fun z => Nat.find_min r p ⟨l,z⟩)

#print axioms PrefijosPar.finitos
#print axioms PrefijosPar.localiza
end PrefijosPar
