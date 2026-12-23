import CodexBPerfilEncuentro

/- Codex B · En una reunión libre, el margen es el mayor de los dos
   desfases absolutos, pasos de T e impares. Se minimiza sobre todas
   las reuniones de la misma pareja. -/
namespace CodexBMargenMinimo
open Salidas Reinicios CodexBPerfilEncuentro CodexBClaseComun CodexBCasiEnClase
open CodexBDesfasesAcotados CodexBEntrada CodexBEscalaFechaPeso
open Real Filter Topology
open scoped Classical
noncomputable section
variable {x z d e k l B : ℕ} {δ p : ℝ}

def gasto (x z d e : ℕ) := max (Nat.dist d e) (Nat.dist (peso d x) (peso e z))
def cita (x z n : ℕ) := ∃ d e, iterar d x=iterar e z ∧ gasto x z d e=n

theorem existe (h : Clase z x) : ∃ n, cita x z n := by
  obtain ⟨a,b,e⟩ := (CodexBIdentidad.shortcut _ _).mp h
  exact ⟨_,a,b,e,rfl⟩

def minimo (z x : ℕ) := if h : Clase z x then Nat.find (existe h) else 0

theorem toca (h : Clase z x) : cita x z (minimo z x) := by
  rw [minimo,dite_eq_left h]
  exact Nat.find_spec (existe h)

theorem menor (t : iterar d x=iterar e z) : minimo z x≤gasto x z d e := by
  have h : Clase z x := (CodexBIdentidad.shortcut _ _).mpr ⟨_,_,t⟩
  rw [minimo,dite_eq_left h]
  exact Nat.find_min' (existe h) ⟨_,_,t,rfl⟩

theorem banda (h : Clase z x) : minimo z x≤B ↔ Acotado z B x := by
  constructor
  · intro p
    obtain ⟨a,b,g,r⟩ := toca h
    unfold gasto Nat.dist at r
    exact ⟨a,b,g,by omega,by omega,by omega,by omega⟩
  rintro ⟨a,b,t,u,v,f,g⟩
  apply (menor t).trans
  unfold gasto Nat.dist
  omega

theorem real (a b : ℕ) : (Nat.dist a b:ℝ)=|(a:ℝ)-b| := by
  rcases le_total a b with t|t
  · rw [Nat.dist_eq_sub_of_le t,Nat.cast_sub t,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast t)
  rw [Nat.dist_eq_sub_of_le_right t,Nat.cast_sub t,abs_of_nonneg]
  exact sub_nonneg.mpr (by exact_mod_cast t)

theorem lectura (x z d e : ℕ) :
    (gasto x z d e:ℝ)=max |tiempo d e| |impares x z d e| := by
  rw [gasto,Nat.cast_max,real,real];rfl

def Tasa (z : ℕ) (p : ℝ) := ∀ δ : ℝ, 0<δ →
  Casi z (fun x=>|escala*minimo z x-p*log x|≤δ*log x)

theorem libre (g : ¬Repite z) (t : iterar d x=iterar e z) (u : iterar k x=iterar l z) :
    tiempo d e=tiempo k l ∧ impares x z d e=impares x z k l := by
  have a : iterar (e+k) z=iterar (l+d) z := by
    rw [sumar,←t,←sumar,Nat.add_comm d,sumar,u,←sumar]
  have j : e+k=l+d := fuga.mp g a
  have w := congrArg (fun n=>peso n z) j
  simp only [Cota.sumaPeso,←t,←u] at w
  have r : peso d x+peso k (iterar d x)=peso k x+peso d (iterar k x) :=
    by rw [←Cota.sumaPeso,←Cota.sumaPeso,Nat.add_comm]
  constructor
  · rw [tiempo,tiempo,sub_eq_sub_iff_add_eq_add]
    exact_mod_cast (show d+l=k+e by omega)
  rw [impares,impares,sub_eq_sub_iff_add_eq_add]
  exact_mod_cast (show peso d x+peso l z=peso k x+peso e z by omega)

theorem fuga_tasa (g : ¬Repite z) : Tasa z 2 := by
  intro ε p
  apply (perfil z p).para
  intro i h q
  obtain ⟨a,b,v,r,s⟩ := q
  obtain ⟨k,l,t,j⟩ := toca h
  obtain ⟨f,u⟩ := libre g t v
  rw [←j,lectura,f,u]
  have y := abs_le.mp r
  have w := abs_le.mp s
  have c := log_natCast_nonneg i
  have b1 := le_abs_self (tiempo a b)
  have b2 := le_max_left |tiempo a b| |impares i z a b|
  have l1 := mul_le_mul_of_nonneg_left (b1.trans b2) CodexBEscalaFechaPeso.pos.le
  refine abs_le.mpr ⟨by linarith,?_⟩
  have p1 := CodexBEscalaFechaPeso.pos
  rw [mul_max_of_nonneg _ _ p1.le,←abs_of_pos p1,←abs_mul,←abs_mul]
  exact sub_le_iff_le_add.mpr (max_le (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩))

end
end CodexBMargenMinimo
#print axioms CodexBMargenMinimo.banda
#print axioms CodexBMargenMinimo.libre
#print axioms CodexBMargenMinimo.fuga_tasa
