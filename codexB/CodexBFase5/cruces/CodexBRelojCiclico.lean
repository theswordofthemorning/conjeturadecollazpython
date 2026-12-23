import CodexBEncuentroReloj

/- Codex B · Si el ciclo final tiene H divisiones y W pasos impares,
   la fracción de la clase que empata con un viajero fijo es 1/(H+cW).
   Es válida incluso si el viajero todavía no estaba en el ciclo. -/
namespace CodexBRelojCiclico
open Hienas CodexBDensidadGao CodexBSaldoRelativo CodexBEncuentroReloj
open CodexBClaseComun CodexBMediaComun CodexBRelojDeClase
open Function Filter Topology
noncomputable section
variable {x y z c d k l s : ℕ}

def final (z s : ℕ) := C^[s] z
def largo (z s : ℕ) := minimalPeriod C (final z s)
def H (z s : ℕ) := mitades (largo z s) (final z s)
def W (z s : ℕ) := triples (largo z s) (final z s)
def costo (z s c : ℕ) := H z s+c*W z s

theorem vuelta (z s : ℕ) : C^[largo z s] (final z s)=final z s := iterate_minimalPeriod

theorem divisiones (p : 0<largo z s) : 0<H z s := by
  by_contra! h
  rcases positivos _ _ (Nat.eq_zero_of_le_zero h) with e|e
  · exact p.ne' e
  rw [vuelta] at e
  omega

theorem impares (v : 0<z) (p : 0<largo z s) : 0<W z s := by
  have g : 0<final z s := by
    by_contra! q
    have h := cota_inferior s z
    unfold final at q
    rw [Nat.eq_zero_of_le_zero q,mul_zero] at h
    omega
  exact CodexBRelojDeClase.impar g p (vuelta _ _)

theorem positivo (p : 0<largo z s) (c : ℕ) : 0<costo z s c :=
  (divisiones p).trans_le (Nat.le_add_right _ _)

theorem compatible (p : 0<largo z s) (c : ℕ) : Coherente z c (costo z s c) :=
  pasado (k:=s) (periodico p (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

theorem vueltas (e : C^[d] y=y) (c a : ℕ) :
    C^[d*a] y=y ∧ saldo c (d*a) y=saldo c d y*a := by
  induction a with
  | zero => simp [cero]
  | succ a ih =>
    rw [Nat.mul_succ,Nat.mul_succ,iterate_add_apply,e,ih.1,suma,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem regresa (p : 0<largo z s) (l : ℕ) : ∃ a, C^[l+a] z=final z s := by
  let d := largo z s
  have h : l≤d*l := Nat.le_mul_of_pos_left _ p
  refine ⟨s+d*l-l,?_⟩
  rw [show l+(s+d*l-l)=d*l+s by omega,iterate_add_apply]
  exact (vueltas (vuelta z s) 0 l).1

theorem alarga (t : C^[k] x=y) (e : C^[d] y=y) (c a : ℕ) :
    C^[k+d*a] x=y ∧ saldo c (k+d*a) x=saldo c k x+saldo c d y*a := by
  rw [suma,t,(vueltas e c a).2,Nat.add_comm k (d*a),iterate_add_apply,t]
  exact ⟨(vueltas e c a).1,rfl⟩

theorem iguala (t : C^[k] x=y) (u : C^[l] z=y) (e : C^[d] y=y)
    (r : saldo c k x ≡ saldo c l z [MOD saldo c d y]) : Empata z c x := by
  let m := saldo c d y
  let a := saldo c k x
  let b := saldo c l z
  have f := alarga t e c (b/m)
  have g := alarga u e c (a/m)
  refine ⟨_,_,f.1.trans g.1.symm,?_⟩
  rw [f.2,g.2]
  change a+m*(b/m)=b+m*(a/m)
  change a%m=b%m at r
  have j := Nat.mod_add_div a m
  have i := Nat.mod_add_div b m
  omega

theorem criterio (p : 0<largo z s) (c : ℕ) :
    Empata z c=Casilla z c (costo z s c) 0 0 := by
  funext i
  apply propext
  refine ⟨fun t=>cae t _,?_⟩
  rintro ⟨k,l,h⟩
  obtain ⟨a,v⟩ := regresa p l
  obtain ⟨g,t⟩ := sigue h a
  rw [zero_add,zero_add] at t
  exact iguala (g.trans v) v (vuelta _ _) t

theorem formula (v : 0<z) (p : 0<largo z s) :
    ∃ μ, Comun (Clase z) μ ∧ 0<μ ∧ ∀ c,
      Comun (Empata z c) (μ/(costo z s c:ℝ)) ∧ ∀ a b, 0<b →
        Tendsto (CodexBClaseReloj.proporcion (Empata z c) (Clase z) a b)
          atTop (𝓝 (1/(costo z s c:ℝ))) := by
  obtain ⟨μ,q,g,h⟩ := CodexBClaseReloj.todas v
  refine ⟨μ,q,g,fun c=>?_⟩
  rw [criterio p]
  exact h _ _ (positivo p c) (compatible p c) 0 0

end
end CodexBRelojCiclico
#print axioms CodexBRelojCiclico.divisiones
#print axioms CodexBRelojCiclico.impares
#print axioms CodexBRelojCiclico.criterio
#print axioms CodexBRelojCiclico.formula
