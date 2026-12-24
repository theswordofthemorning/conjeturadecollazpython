import CodexBAvocetasAnchoIndependienteDeLasClases

/- Codex B · R858 · Avocetas. El margen R y la constante de la cota se fijan antes de elegir cualquier fila. Se exige 4w ≤ d ≤ 4w+R para todas las columnas del tramo. -/
namespace CodexBAvocetasUnMargenFijoDebajoDelCuarto
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo)
open CodexBAvocetasCuentaDeUnaFibra (cuenta)
open CodexBAvocetasTramosDisjuntosDelTablero (Tramos)
open CodexBAvocetasTramosEnUnaFibraTernaria (Salida cantidad)
open CodexBAvocetasUnaExponencialConElPesoFijado (fijo)
open CodexBAvocetasUnaFibraDePesoCercanoAlCuarto (amplia)
open CodexBAvocetasColumnas (Invariantes Distingue columnas)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasFranjas (coloca)
open CodexBAvocetasAnchoIndependienteDeLasClases (Frecuencia depende)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a m d L R q B n i w y s : ℕ} {G : Tabla}

def ConPeso (n a m L R K : ℕ) :=
  ∀ G, Invariantes G → Distingue (G n) → ∃ D, ∀ d≥D, ∀ e, ∃ w y,
    4*w≤d ∧ d≤4*w+R ∧ y%3≠0 ∧ y<3^w ∧ lee n G (3^w*m) y=e ∧
      ∃ N, 33^d≤K*25^d*N ∧ Tramos d L N (Salida a m d w y)

theorem margen (b : Frecuencia n m B) (p : 0<m) (a L : ℕ) :
    ∃ R K, ConPeso n a m L R K := by
  obtain ⟨H,s,g⟩ := cantidad p a L
  let C := H+4*(s+B+5)+58
  refine ⟨C+3,33^(C+3)*3,fun G u o=>?_⟩
  obtain ⟨A,f⟩ := b G u o
  refine ⟨C+4*A,fun d l e=>?_⟩
  let t := (d-C)/4
  have j : C+4*t≤d ∧ d≤4*t+(C+3) := by unfold t;omega
  obtain ⟨w,k,v,y,c,r,z⟩ := f (s+5+t) (by unfold t;omega) e
  refine ⟨w,y,by unfold C at j;omega,by omega,c,r,z,?_⟩
  let x := w-(s+t)
  let h := d-(H+4*t)
  have eq : w=s+(x+t) := by unfold x;omega
  have a' : 5≤x := by unfold x;omega
  have b' : 4*x+58≤h := by unfold x h;unfold C at j;omega
  refine ⟨_,amplia j.2 (fijo a' b' c t) (by omega),?_⟩
  have e' : d=H+(h+4*t) := by unfold h;unfold C at j;omega
  rw [eq] at r
  have z' := g (h+4*t) _ _ r
  rwa [←eq,←e'] at z'

theorem prefijado (p : 0<m) (n a L : ℕ) : ∃ R K, ConPeso n a m L R K := by
  obtain ⟨B,b⟩ := depende p n
  exact margen b p a L

end CodexBAvocetasUnMargenFijoDebajoDelCuarto
#print axioms CodexBAvocetasUnMargenFijoDebajoDelCuarto.margen
#print axioms CodexBAvocetasUnMargenFijoDebajoDelCuarto.prefijado
