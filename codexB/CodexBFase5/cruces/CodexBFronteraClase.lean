import CodexBTresRestos
import CodexBClaseComun

/- Codex B · Una clase de reunión fija frente a su complemento. -/
namespace CodexBFronteraClase
open Filter Topology Finset IgualdadIdentitaria CodexBClaseComun CodexBMediaComun
open CodexBPeriodicas CodexBDiscrepancia CodexBTresRestos CodexBPliegue Auditoria
open scoped Classical
noncomputable section
variable {m y x u r : ℕ} {p q : ℝ}

def marca (m x : ℕ) : ℝ := if Clase m x then 1 else 0

theorem misma (m : ℕ) (h : Identicos x y) : marca m x=marca m y := by
  have e : Clase m x ↔ Clase m y :=
    ⟨fun v=>identicos_trans (identicos_symm h) v,fun v=>identicos_trans h v⟩
  simp only [marca,e]

theorem par (m : ℕ) : Par (marca m) := by
  intro n
  apply misma
  refine ⟨1,0,?_⟩
  change paso (2*n)=n
  rw [paso_par (by omega)]
  omega

theorem impar (m : ℕ) : Impar (marca m) := by
  intro n
  apply misma
  apply identicos_symm
  refine ⟨2,0,?_⟩
  change paso (paso (2*n+1))=3*n+2
  rw [paso_impar (n:=2*n+1) (by omega),paso_par (by omega)]
  omega

theorem distintas (d : ¬Identicos m y) (h : Comun (Clase m) p) (g : Comun (Clase y) q) :
    p+q≤1 := by
  have l := (h 0 1 (by decide)).add (g 0 1 (by decide))
  apply le_of_tendsto l
  filter_upwards [eventually_ge_atTop 1] with N t
  have dis : Disjoint ((range N).filter (sobre (Clase m) 0 1))
      ((range N).filter (sobre (Clase y) 0 1)) := by
    rw [disjoint_left]
    intro i a b
    exact d (identicos_trans (identicos_symm (mem_filter.mp a).2) (mem_filter.mp b).2)
  have le := card_le_card (union_subset
    (filter_subset (sobre (Clase m) 0 1) (range N))
    (filter_subset (sobre (Clase y) 0 1) (range N)))
  rw [card_union_of_disjoint dis,card_range] at le
  have k : (0:ℝ)<N := by exact_mod_cast t
  unfold media cuenta
  rw [← add_div,div_le_iff₀ k,one_mul]
  exact_mod_cast le

theorem intermedia (a : 0<m) (b : 0<y) (d : ¬Identicos m y) :
    ∃ p, Comun (Clase m) p ∧ 0<p ∧ p<1 := by
  obtain ⟨p,h,l⟩ := positiva a
  obtain ⟨q,g,t⟩ := positiva b
  exact ⟨p,h,l,by linarith only [distintas d h g,t]⟩

theorem continua (a : 0<m) (b : 0<y) (d : ¬Identicos m y) (l : 0<u) (r : ℕ) :
    ¬Arbol (fun n=>marca m (u*n+r)) := by
  obtain ⟨p,h,t,z⟩ := intermedia a b d
  apply Arbol.variacion_infinita _ t z
  · refine (h r u l).congr' (Eventually.of_forall fun N=>?_)
    have e : sobre (Clase m) r u=(fun i=>Clase m (u*i+r)) := by
      funext i
      unfold sobre
      rw [add_comm r]
    simp only [media,cuenta,e,Arbol.acum,marca,sum_boole]
  · intro i
    unfold marca
    split <;> simp

theorem tres (a : 0<m) (b : 0<y) (d : ¬Identicos m y) (l : r<3) :
    ¬Fila (marca m) r := by
  intro h
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · apply continua a b d (by decide : 0<1) 0
    simpa only [one_mul,add_zero] using cero (par m) (impar m) h
  · have g := CodexBTresRestos.uno (par m) h
    apply continua a b d (by decide : 0<3) 1
    unfold centro at g
    exact g
  · apply continua a b d (by decide : 0<3) 0
    have g := dos (par m) (impar m) h
    unfold triple at g
    simpa only [add_zero] using g

theorem distancia (a : 0<m) (b : 0<y) (d : ¬Identicos m y) (l : 0<u) :
    ¬Casi (fun n=>marca m (u*(3*n+1))) (fun n=>marca m (u*(3*n+2))) := by
  let f := fun k=>marca m (u*k)
  have p : Par f := by
    intro n
    dsimp [f]
    rw [show u*(2*n)=2*(u*n) by ring,par]
  intro e
  have g := uno p e
  apply continua a b d (Nat.mul_pos l (by decide : 0<3)) u
  unfold centro at g
  simpa only [f,mul_add,mul_one,mul_assoc] using g

end
end CodexBFronteraClase
#print axioms CodexBFronteraClase.intermedia
#print axioms CodexBFronteraClase.continua
#print axioms CodexBFronteraClase.tres
#print axioms CodexBFronteraClase.distancia
