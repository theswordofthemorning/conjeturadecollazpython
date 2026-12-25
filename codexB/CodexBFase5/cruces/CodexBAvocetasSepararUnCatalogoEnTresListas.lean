import CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres

/- Codex B · R2145 · Avocetas. Cualquier catálogo finito de
subprogresiones con fórmula afín se separa por el primer trito si
no existe una fórmula única en ninguna cola. Se conserva el coste. -/
namespace CodexBAvocetasSepararUnCatalogoEnTresListas
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres (Subregla)
open CodexBAvocetasDosSubprogresionesSiempreDejanUnResto (trito)

abbrev Lista := List (ℕ × ℕ)
def sitio (x D U a : ℕ) := x+modulo D U*a
def Alguna (x D U : ℕ) := ∃a,Unica (sitio x D U a) D U
def Valida (x D U : ℕ) (L : Lista) :=
  ∀p∈L,0<p.2 ∧ Subregla (sitio x D U p.1) D U p.2
def Tapa (L : Lista) := ∃N,∀t≥N,∃p∈L,∃i : ℕ,t=p.1+p.2*i
def Cubre (x D U n : ℕ) :=
  ∃L : Lista,L.length≤n ∧ Valida x D U L ∧ Tapa L

def parte (r : ℕ) (L : Lista) :=
  (L.filter (fun p=>decide (p.1%3=r))).map (fun p=>(p.1/3,p.2/3))

variable {x D U a b c r n : ℕ} {L : Lista}

theorem positivo (g : Cubre x D U n) : 0<n := by
  obtain ⟨L,h,_,N,v⟩ := g
  obtain ⟨p,e,_⟩ := v N le_rfl
  exact (List.length_pos_of_mem e).trans_le h

theorem suma (L : Lista) :
    (parte 0 L).length+(parte 1 L).length+(parte 2 L).length=L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h : p.1%3<3 := Nat.mod_lt _ (by decide)
    unfold parte at *
    interval_cases e : p.1%3 <;> simp [e] at * <;> omega

theorem desplaza (x D U a r : ℕ) :
    sitio (sitio x D U r) D (U+1) a=sitio x D U (r+3*a) := by
  unfold sitio modulo
  rw [pow_succ]
  ring

theorem cambia : Subregla a D (U+1) b ↔ Subregla a D U (3*b) := by
  unfold Subregla
  have h : modulo D (U+1)*b=modulo D U*(3*b) := by
    unfold modulo
    rw [pow_succ]
    ring
  rw [h]

theorem divide (f : ¬Alguna x D U) (g : Valida x D U L) {p : ℕ × ℕ}
    (l : p∈L) : 3 ∣ p.2 :=
  trito (g p l).1 (fun u=>f ⟨p.1,u⟩) (g p l).2

theorem valida (f : ¬Alguna x D U) (g : Valida x D U L) (r : ℕ) :
    Valida (sitio x D U r) D (U+1) (parte r L) := by
  intro v e
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨l,t⟩ := List.mem_filter.mp h
  obtain ⟨a,z⟩ := g p l
  have d := Nat.mul_div_cancel' (divide f g l)
  have j := of_decide_eq_true t
  have w := Nat.mod_add_div p.1 3
  rw [j] at w
  change 0<p.2/3 ∧ Subregla (sitio (sitio x D U r) D (U+1) (p.1/3)) D (U+1) (p.2/3)
  rw [desplaza,w,cambia,d]
  exact ⟨by omega,z⟩

theorem separa (f : ¬Alguna x D U) (g : Valida x D U L) (h : Tapa L)
    (l : r<3) : Cubre (sitio x D U r) D (U+1) (parte r L).length := by
  obtain ⟨N,h⟩ := h
  refine ⟨_,le_rfl,valida f g r,N,fun t a=>?_⟩
  obtain ⟨p,m,i,b⟩ := h (r+3*t) (by omega)
  have d := Nat.mul_div_cancel' (divide f g m)
  have e : p.1%3=r := by
    have w := congrArg (·%3) b
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l] at w
    conv_rhs at w => rw [←d,mul_assoc,Nat.add_mul_mod_self_left]
    exact w.symm
  refine ⟨_,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨m,decide_eq_true e⟩,rfl⟩,i,?_⟩
  rw [←d,mul_assoc] at b
  change t=p.1/3+p.2/3*i
  omega

end CodexBAvocetasSepararUnCatalogoEnTresListas
#print axioms CodexBAvocetasSepararUnCatalogoEnTresListas.positivo
#print axioms CodexBAvocetasSepararUnCatalogoEnTresListas.suma
#print axioms CodexBAvocetasSepararUnCatalogoEnTresListas.desplaza
#print axioms CodexBAvocetasSepararUnCatalogoEnTresListas.cambia
#print axioms CodexBAvocetasSepararUnCatalogoEnTresListas.divide
#print axioms CodexBAvocetasSepararUnCatalogoEnTresListas.valida
#print axioms CodexBAvocetasSepararUnCatalogoEnTresListas.separa
