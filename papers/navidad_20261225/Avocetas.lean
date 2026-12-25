import ElMismoEntero
import CodexBAvocetasUnaParejaEnLugarDeDos

/-!
Apéndice del artículo. Intercala los certificados de un tramo y las
parejas altas de Avocetas, importando los módulos del laboratorio.
Los nombres "iterar" y "Cita" sin prefijo son los de ElMismoEntero.
-/
namespace Vicunas.Navidad

open CodexBAvocetasUnaReglaParaCuatroEntradas (Nivel)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una debilita)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (todo)
open CodexBAvocetasOchentaPasosParaLaBase (a_uno)
open CodexBAvocetasLaInduccionPorAlturas (tiempo)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj arriba)
open CodexBAvocetasDecision (tablero)

theorem mismo_mapa (j n : Nat) : iterar j n = Salidas.iterar j n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterar,ih,Salidas.sumar]
    rfl

/-- Comprobar las dos ramas altas en todas las columnas, por dos relojes. -/
def Altas (d q : Nat) : Prop :=
  ∀ i, 0 < i → i < 2^d → Cita q (i+2*2^d) (i+3*2^d)

theorem mismo_nivel (d q : Nat) : Altas d q ↔ Nivel (Una q) (2^d) := by
  unfold Altas Cita
  simp only [mismo_mapa]
  rfl

theorem mismo_tablero (d : Nat) :
    (∃ q, Altas d q) ↔ (∃ q, tablero 0 1 0 d q = true) := by
  rw [arriba,reloj]
  exact exists_congr (fun q => mismo_nivel d q)

/-- Todos los orígenes menores que 4D llegan en q pasos o menos. -/
theorem desde_arriba {d q : Nat} (h : Prefijo (Raiz q) (2^(d+2)-1)) :
    Altas d q := by
  intro i hi u
  rw [Nat.pow_succ,Nat.pow_succ] at h
  obtain ⟨j,r,e⟩ := h (i+2*2^d) (by omega) (by omega)
  obtain ⟨k,s,f⟩ := h (i+3*2^d) (by omega) (by omega)
  exact ⟨j,r,k,s,e.trans f.symm⟩

theorem hacia_abajo {d q : Nat} (h : Altas d q) :
    Prefijo (Raiz (81+16*(d-7)*q)) (2^(d+1)-1) := by
  intro x hx u
  have p : 0 < 2^(d+1) := Nat.two_pow_pos _
  obtain ⟨j,r,e⟩ := a_uno (todo (debilita ((mismo_nivel d q).mp h)) x
    (by omega) (by omega))
  have g : tiempo d q 80 + 1 = 81+16*(d-7)*q := by unfold tiempo; ring
  exact ⟨j,by omega,by rw [mismo_mapa,e]⟩

/-- Coste explícito de convertir un certificado en ambos sentidos. -/
theorem dos_relojes (d s : Nat) :
    (Prefijo (Socio s) (2^(d+2)-1) → Altas d ((2^(d+2)-1-1)*s+1)) ∧
    (Altas d s → Prefijo (Raiz (81+16*(d-7)*s)) (2^(d+1)-1)) :=
  ⟨fun h => desde_arriba (plazo_lineal h),hacia_abajo⟩

def Tramo (E : Test) (d : Nat) := Plazo E (2^(d+1)-1)
def Parejas (d : Nat) := ∃ q, Altas d q

theorem intercalacion {E : Test} (a : Admisible E) (d : Nat) :
    (Tramo E (d+1) → Parejas d) ∧ (Parejas d → Tramo E d) := by
  unfold Tramo
  rw [mismo_prefijo a raiz (2^(d+1+1)-1), mismo_prefijo a raiz (2^(d+1)-1)]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,desde_arriba h⟩
  · rintro ⟨q,h⟩
    exact ⟨_,hacia_abajo h⟩

theorem se_hereda (d : Nat) : Parejas (d+1) → Parejas d :=
  (intercalacion raiz d).1 ∘ (intercalacion raiz (d+1)).2

theorem primera_falla {E : Test} (a : Admisible E) {h : Nat}
    (anteriores : ∀ d < h, Tramo E d) (fallo : ¬Tramo E h) :
    (∀ d, d+1 < h → Parejas d) ∧ ¬Parejas h := by
  exact ⟨fun d l => (intercalacion a d).1 (anteriores (d+1) l),
    fun b => fallo ((intercalacion a h).2 b)⟩

#print axioms mismo_mapa
#print axioms mismo_nivel
#print axioms mismo_tablero
#print axioms dos_relojes
#print axioms intercalacion
#print axioms se_hereda
#print axioms primera_falla

end Vicunas.Navidad
