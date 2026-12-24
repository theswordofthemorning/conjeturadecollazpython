import CodexBAvocetasElAmarreDeUnaSolaAltura

/- Codex B · R895 · Avocetas. Para una fila invariante, si aparece una columna impar, hay alguna en cada altura posterior. Se conserva el fallo frente a cualquier plazo. -/
namespace CodexBAvocetasLaPrimeraAlturaQueNoCierra
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (Fase Piso menor)
open CodexBAvocetasTresNivelesYTodoElIntervalo (basta todos)
open CodexBAvocetasElTableroTernarioConRelojes (nivel ramas fuerza)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (Resuelta clase marcas reloj parejas)
open CodexBAvocetasLasDosFamiliasDeNueveBits (Incidencia)
open CodexBAvocetasLasCincoAlturasIniciales (fase)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasSeguirUnaExcepcionConcreta (Falla)
open CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir (existe excluye nunca)
open IgualdadIdentitaria (LlegaA1 Collatz)
variable {w W x q D : ℕ} {f : Fila}

theorem sube (C : Incidencia) (u : Respeta f) (e : w≤W) (h : Falla f (w,x)) :
    ∃ y, Falla f (W,y) := by
  have b : 0<w := h.1
  by_contra n
  have a : Fase (3^W) f := fun y p l=>Bool.eq_false_iff.mpr
    (fun t=>n ⟨y,b.trans_le e,p,l,t⟩)
  have l := (fase C u (b.trans_le e)).mp a
  have s := (fase C u b).mpr (menor l (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) e)))
  exact Bool.false_ne_true ((s _ h.2.1 h.2.2.1).symm.trans h.2.2.2)

def Hay (f : Fila) (w : ℕ) := ∃ x, Falla f (w,x)

theorem frontera (C : Incidencia) (u : Respeta f) (h : ∃ w, Hay f w) :
    ∃ w, 6≤w ∧ ∀ W, Hay f W ↔ w≤W := by
  classical
  let n := Nat.find h
  have a : Hay f n := Nat.find_spec h
  obtain ⟨x,t⟩ := a
  refine ⟨n,?_,fun W=>⟨fun p=>Nat.find_min' h p,fun p=>sube C u p t⟩⟩
  by_contra! b
  have l : 3^n≤3^5 := Nat.pow_le_pow_right (by decide) (by omega)
  have z : Piso (4*3^n) f := fun i p c=>CodexBAvocetasLasCincoAlturasIniciales.primeros u (by omega) (by omega)
  have r := (fase C u (w:=n) t.1).mpr z
  exact Bool.false_ne_true ((r _ t.2.1 t.2.2.1).symm.trans t.2.2.2)

theorem colapso (C : Incidencia) : ¬Collatz ↔
    ∃ w, 6≤w ∧ (∀ W, 0<W → W<w → ∃ q, nivel (3^W) q=true) ∧
    ∀ W≥w, ∃ x, Falla (marca 1) (W,x) ∧ ∀ q, acierta q (ramas (3^W) x)=false := by
  constructor
  · intro g
    obtain ⟨⟨a,x⟩,t⟩ := existe g
    obtain ⟨w,b,r⟩ := frontera C (conserva 1) ⟨a,x,t⟩
    refine ⟨w,b,?_,?_⟩
    · intro W p l
      have h : Fase (3^W) (marca 1) := fun i v c=>Bool.eq_false_iff.mpr
        (fun e=>l.not_ge ((r W).mp ⟨i,p,v,c,e⟩))
      apply (CodexBAvocetasElAmarreDeUnaSolaAltura.equivalencia C p).mpr
      exact (marcas _).mp ((fase C (conserva 1) p).mp h)
    intro W v
    obtain ⟨y,h⟩ := (r W).mpr v
    exact ⟨y,h,excluye (conserva 1) h⟩
  rintro ⟨w,_,_,h⟩ g
  obtain ⟨_,t,_⟩ := h w le_rfl
  exact nunca g t

end CodexBAvocetasLaPrimeraAlturaQueNoCierra
#print axioms CodexBAvocetasLaPrimeraAlturaQueNoCierra.sube
#print axioms CodexBAvocetasLaPrimeraAlturaQueNoCierra.frontera
#print axioms CodexBAvocetasLaPrimeraAlturaQueNoCierra.colapso
