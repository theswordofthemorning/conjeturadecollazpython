import CodexBBandasV

/- Codex B · Supremo del factor entre altura y parte multiplicativa
   en las primeras llegadas desde sitios primos con tres de una clase.
   La definición y las cotas tienen sentido también si hay repetición. -/
namespace CodexBConstanteClase
open Salidas Reinicios IgualdadIdentitaria CodexBIdentidad CodexBArbolCima
open CodexBPerdidasV CodexBCima CodexBEntrada CodexBPrimerExceso CodexBBandasV
variable {x y i j b p q : ℕ} {u : ℝ}

noncomputable def razon (y i : ℕ) : ℝ :=
  (2^i*iterar i y:ℕ)/(3^peso i y*y:ℕ)

def datos (x : ℕ) : Set ℝ :=
  {u | ∃ y i b, Identicos x y ∧ y%3≠0 ∧ Llega b i y ∧ razon y i=u}

noncomputable def factor (x : ℕ) := sSup (datos x)

theorem cambio (h : Identicos x y) : factor x=factor y := by
  have v : datos x=datos y := by
    ext z
    constructor
    · rintro ⟨a,i,b,t,g,f,rfl⟩
      exact ⟨a,i,b,identicos_trans (identicos_symm h) t,g,f,rfl⟩
    rintro ⟨a,i,b,t,g,f,rfl⟩
    exact ⟨a,i,b,identicos_trans h t,g,f,rfl⟩
  rw [factor,factor,v]

theorem superior (h : Llega b i y) : razon y i≤(2:ℝ)^620 := by
  have p := pos (fin h)
  rw [razon,div_le_iff₀ (by positivity),h.1]
  have t := CodexBAlturaPrecio.cota h
  rw [mul_comm (2^620),←mul_assoc,mul_comm _ (2^620)] at t
  exact_mod_cast t

theorem acotado (x : ℕ) : BddAbove (datos x) := by
  refine ⟨(2:ℝ)^620,?_⟩
  rintro _ ⟨_,_,_,_,_,l,rfl⟩
  exact superior l

theorem primero (p : 0<x) : ∃ u∈datos x, 1<u := by
  obtain ⟨a,v⟩ := primer p
  let z := iterar a x
  have m : z%3≠0 := by unfold z;omega
  obtain ⟨k,_,y,_,w,_⟩ := CodexBDosEntradas.dos m
  have t := (crece w.impar).1
  have r : Identicos x y := (shortcut _ _).mpr ⟨a,k,w.ruta.1.symm⟩
  have g : Llega (T y-1) 1 y := by
    refine ⟨by rw [iterar,iterar];omega,?_⟩
    intro i l
    rw [show i=0 by omega,iterar];omega
  refine ⟨_,⟨y,1,T y-1,r,w.sigue,g,rfl⟩,?_⟩
  have u := w.impar
  have f : 0<y := by omega
  rw [razon,lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show 3^peso 1 y*y<2^1*iterar 1 y by
    simp [peso,u,iterar,T]
    omega)

theorem no_vacio (p : 0<x) : (datos x).Nonempty :=
  let ⟨u,r,_⟩ := primero p
  ⟨u,r⟩

theorem limites (p : 0<x) : 1<factor x ∧ factor x≤(2:ℝ)^620 := by
  obtain ⟨u,r,l⟩ := primero p
  refine ⟨l.trans_le (le_csSup (acotado _) r),csSup_le (no_vacio p) ?_⟩
  rintro _ ⟨_,_,_,_,_,g,rfl⟩
  exact superior g

end CodexBConstanteClase

#print axioms CodexBConstanteClase.cambio
#print axioms CodexBConstanteClase.superior
#print axioms CodexBConstanteClase.limites
