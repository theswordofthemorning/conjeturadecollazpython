import CodexBExtremoReloj

/- Codex B · En la clase del 1 una lista finita de relojes se reduce
   a un único reloj. Su período es el mínimo común múltiplo. -/
namespace CodexBRelojesFinitos
open Salidas Reinicios CodexBEncuentroReloj CodexBRelojCiclico
open CodexBExtremoReloj CodexBSaldoRelativo CodexBMediaComun
open CodexBClaseComun CodexBDesfasesAcotados IgualdadIdentitaria
open Finset Filter Topology
variable {x z d e c m : ℕ} {S : Finset ℕ}

def periodo (S : Finset ℕ) := S.lcm (fun c=>c+2)
def Simultaneos (z : ℕ) (S : Finset ℕ) (x : ℕ) := ∀ c∈S, Empata z c x
def diferencia (d x e z : ℕ) :=
  Nat.dist (d+2*peso e z) (e+2*peso d x)

theorem dentro (u : Identicos z 1) (h : Empata z c x) : Identicos x 1 :=
  identicos_trans (CodexBSaldoRelativo.dentro (cae h 1)) u

theorem escala (a b i j c : ℕ) :
    a+c*i≡b+c*j [MOD c+2] ↔ c+2∣Nat.dist (a+2*j) (b+2*i) := by
  have l : a+c*i+(2*i+2*j)≡a+2*j [MOD c+2] := by
    rw [show a+c*i+(2*i+2*j)=a+2*j+(c+2)*i by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have r : b+c*j+(2*i+2*j)≡b+2*i [MOD c+2] := by
    rw [show b+c*j+(2*i+2*j)=b+2*i+(c+2)*j by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have h := CodexBSegundoReloj.modulo (a+2*j) (b+2*i) 1 (c+2)
  simp only [one_mul] at h
  rw [←h]
  exact ⟨fun g=>l.symm.trans ((g.add_right _).trans r),
    fun g=>Nat.ModEq.add_right_cancel' _ (l.trans (g.trans r.symm))⟩

theorem cuenta (u : iterar d x=1) (t : iterar e z=1) (c : ℕ) :
    Empata z c x ↔ c+2∣diferencia d x e z := by
  have h : Identicos z 1 := (CodexBIdentidad.shortcut _ _).mpr ⟨e,0,t⟩
  obtain ⟨s,p,q,r⟩ := raiz h
  have l : 0<largo z s := by omega
  rw [criterio l,CodexBSaldoAtajo.atajo (compatible l c) (u.trans t.symm),
    zero_add,zero_add,costo,q,r,mul_one,add_comm 2 c,diferencia]
  exact escala _ _ _ _ _

theorem grande (h : S.Nonempty) : 2≤periodo S := by
  obtain ⟨i,t⟩ := h
  have p : 0<periodo S := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (by intro j _;omega))
  exact (show 2 ≤ i+2 by omega).trans (Nat.le_of_dvd p (dvd_lcm t))

theorem reduce (u : Identicos z 1) (h : S.Nonempty) :
    Simultaneos z S=Empata z (periodo S-2) := by
  obtain ⟨e,t⟩ := CodexBEntrada.llega CodexBCancelarTotal.uno u
  have l := grande h
  funext x
  apply propext
  by_cases p : Identicos x 1
  · obtain ⟨d,v⟩ := CodexBEntrada.llega CodexBCancelarTotal.uno p
    rw [cuenta v t,Nat.sub_add_cancel l,periodo,Finset.lcm_dvd_iff]
    exact forall_congr' fun i=>forall_congr' fun _=>cuenta v t i
  obtain ⟨c,g⟩ := h
  exact ⟨fun f=>(p (dentro u (f c g))).elim,fun f=>(p (dentro u f)).elim⟩

theorem fraccion (v : 0<z) (u : Identicos z 1) (h : S.Nonempty) :
    ∃ μ, Comun (Clase z) μ ∧ 0<μ ∧
      Comun (Simultaneos z S) (μ/(periodo S:ℝ)) ∧ ∀ a b, 0<b →
        Tendsto (CodexBClaseReloj.proporcion (Simultaneos z S) (Clase z) a b)
          atTop (𝓝 (1/(periodo S:ℝ))) := by
  obtain ⟨s,p,q,r⟩ := raiz u
  obtain ⟨μ,g,t,f⟩ := formula v (by omega : 0<largo z s)
  refine ⟨μ,g,t,?_⟩
  have i := f (periodo S-2)
  rw [costo,q,r,mul_one,add_comm 2,Nat.sub_add_cancel (grande h)] at i
  rw [reduce u h]
  exact i

theorem todos (v : 0<z) : Comun (fun x=>∀ c, Empata z c x) 0 := by
  rw [show (fun x=>∀ c, Empata z c x)=Pareja z from
    funext fun _=>propext (CodexBExtremoReloj.todos v).symm]
  exact pareja v

end CodexBRelojesFinitos
#print axioms CodexBRelojesFinitos.cuenta
#print axioms CodexBRelojesFinitos.reduce
#print axioms CodexBRelojesFinitos.fraccion
#print axioms CodexBRelojesFinitos.todos
