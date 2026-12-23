import CodexBMorseEnUnTramoFinito
import CodexBLaCotaQueFalta

/- Codex B · R269. Decisión finita exacta. Basta observar
   las posiciones 0..h+3K si x<2^h. Si no se repite una
   altura en 0..K, hay K+1 bloques distintos de K cifras. -/
namespace CodexBCuantasPalabrasAntesDeVolver
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBCuatroCifrasHastaUnaAltura (entero altura)
open CodexBMorseEnUnTramoFinito (lista Muchas fuerza)
open CodexBInduccionEnCincoLetras (Periodo)
open CodexBLecturaEnUnaSolaCola (quita)
open CodexBCincoPosiciones (corto)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x h K i j N : ℕ}
set_option maxHeartbeats 1650000

def Retorno (x K : ℕ) := ∃ i j, i<j ∧ j≤K ∧ U^[i] x=U^[j] x

theorem aparece (p : Sitio x) (u : ∀ j≤K, U^[j] x<2^h)
    (l : h+2*K≤N) (a : ¬Muchas x K N) : Retorno x K := by
  obtain ⟨i,j,t,r,v⟩ := fuerza (by omega) a
  obtain ⟨d,g⟩ := Nat.exists_eq_add_of_le t.le
  have e : U^[j] x=U^[d] (U^[i] x) := by rw [←Function.iterate_add_apply,add_comm d,g]
  have z := u j r
  rw [e] at v z
  exact ⟨i,j,t,r,by rw [e];exact (entero (mantiene p i) (u i (by omega)) z
    (by omega) (acorta v (by omega))).symm⟩

theorem antes (h : Retorno x K) (n : ℕ) :
    ∃ j<K, U^[n] x=U^[j] x := by
  obtain ⟨i,k,l,r,e⟩ := h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases s : n<k
    · exact ⟨n,by omega,rfl⟩
    obtain ⟨j,t,v⟩ := ih (n-k+i) (by omega)
    exact ⟨j,t,by
      rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at v
      exact v⟩

theorem faltan (h : Retorno x K) (N : ℕ) : ¬Muchas x K N := by
  rintro ⟨f,t⟩
  choose r u v using fun i=>antes h (f i).val
  let g (i : Fin (K+1)) : Fin K := ⟨r i,u i⟩
  obtain ⟨i,j,l,w⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have a : r i=r j := congrArg Fin.val w
  apply l
  apply t
  rw [lista,lista,v i,v j,a]
  intro _ _
  rfl

theorem exacto (p : Sitio x) (u : x<2^h) (l : h+3*K≤N) :
    Retorno x K ↔ ¬Muchas x K N := by
  refine ⟨fun g=>faltan g _,aparece (h:=h+K) p (fun j t=>?_) (by omega)⟩
  exact (altura p u j).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem periodo (t : Retorno x K) : Periodo x K := by
  obtain ⟨i,j,a,l,e⟩ := t
  exact ⟨i,j-i,by omega,by omega,by
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel a.le,e]⟩

theorem exige (p : Sitio x) (u : x<2^h) (l : h+3*K≤N) (a : ¬Periodo x K) :
    Muchas x K N := Classical.byContradiction fun g=>a (periodo ((exacto p u l).mpr g))

theorem intervalo (p : Sitio x) (u : x<2^h) (a : ¬Periodo x K) (i : ℕ) :
    Muchas (U^[i] x) K (h+i+3*K) :=
  exige (mantiene p i) (altura p u i) le_rfl (fun t=>a (quita t))

theorem excepcion (p : Sitio x) (u : x<2^h) (t : K≤1822)
    (a : ¬Identicos x 1) (i : ℕ) : Muchas (U^[i] x) K (h+i+3*K) := by
  apply intervalo p u
  rintro ⟨j,d,l,b,e⟩
  exact a (corto p ⟨j,d,l,b.trans t,e⟩)

end CodexBCuantasPalabrasAntesDeVolver
#print axioms CodexBCuantasPalabrasAntesDeVolver.aparece
#print axioms CodexBCuantasPalabrasAntesDeVolver.antes
#print axioms CodexBCuantasPalabrasAntesDeVolver.faltan
#print axioms CodexBCuantasPalabrasAntesDeVolver.exacto
#print axioms CodexBCuantasPalabrasAntesDeVolver.intervalo
#print axioms CodexBCuantasPalabrasAntesDeVolver.excepcion

