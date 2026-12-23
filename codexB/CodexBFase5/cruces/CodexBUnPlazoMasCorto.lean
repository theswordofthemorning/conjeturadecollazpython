import CodexBCuantasCifrasPuedenSubir

/- Codex B · R283. De h+3K a h+K. Para reconocer una
   repetición de alturas basta x<2^h y leer h+K cifras
   de cada una de las K+1 posiciones. -/
namespace CodexBUnPlazoMasCorto
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo)
open CodexBPalabrasDeCincoLetras (mantiene cotas tiempo)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBCuantasCifrasPuedenSubir (altura ultimo subidas)
open CodexBPrimerasPosicionesDeUnTexto (cuenta)
open CodexBCuentaExactaDeVentanas (completa)
open CodexBCuantasPalabrasAntesDeVolver (Retorno periodo)
open CodexBCincoPosiciones (corto)
open CodexBLecturaEnUnaSolaCola (quita)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x h i j n d K N : ℕ}
set_option maxHeartbeats 1550000

noncomputable def texto (x i : ℕ) := cifra (U^[i] x)

theorem copia : CodexBPrimerasPosicionesDeUnTexto.Igual (texto x) i j n ↔
    Igual (U^[i] x) (U^[j] x) n := by
  unfold CodexBPrimerasPosicionesDeUnTexto.Igual Igual texto
  exact forall_congr' fun a=>forall_congr' fun _=>by
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,add_comm a i,add_comm a j]

theorem vuelve (p : Sitio x) (l : x<2^h) (a : 0<d)
    (g : Igual x (U^[d] x) (h+d)) : x=U^[d] x := by
  obtain ⟨i,b,e,t,u⟩ := ultimo p l a (acorta g (by omega))
  have f := al_leer (g i e) u
  have m := (codigo p (mantiene p d) (n:= i)).mpr ⟨acorta g e.le,by
    rw [←de_sitio (mantiene p _),←de_sitio (mantiene (mantiene p d) _),f]⟩
  have v : 2^(h+subidas x d)≤9*2^tiempo x i := by
    calc
      _ ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) t
      _ = 2*2^i := by rw [pow_succ']
      _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (cotas x i).1)
  exact Nat.ModEq.eq_of_lt_of_lt m
    (l.trans_le ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans v))
    ((altura p l d).trans_le v)

theorem dos (p : Sitio x) (l : x<2^h) (a : i<j) (b : h+j≤N) :
    CodexBPrimerasPosicionesDeUnTexto.Igual (texto x) i j N ↔ U^[i] x=U^[j] x := by
  rw [copia]
  constructor
  · intro g
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a.le
    rw [add_comm i d,Function.iterate_add_apply] at g ⊢
    exact vuelve (mantiene p i) (CodexBCuatroCifrasHastaUnaAltura.altura p l i)
      (by omega) (acorta g (by omega))
  intro g
  rw [g]
  exact fun _ _=>rfl

theorem exacto (p : Sitio x) (l : x<2^h) (b : h+K≤N) :
    cuenta (texto x) K N≤K ↔ Retorno x K := by
  rw [completa le_rfl,Nat.add_sub_cancel,or_iff_right (by omega : ¬N<K)]
  exact ⟨fun ⟨i,j,a,u,g⟩=>⟨i,j,a,u,(dos p l a (by omega)).mp g⟩,
    fun ⟨i,j,a,u,g⟩=>⟨i,j,a,u,(dos p l a (by omega)).mpr g⟩⟩

theorem excepcion (p : Sitio x) (l : x<2^h) (t : K≤1822)
    (a : ¬Identicos x 1) (i : ℕ) : K<cuenta (texto (U^[i] x)) K (h+i+K) := by
  by_contra! r
  have y := (exacto (mantiene p i) (CodexBCuatroCifrasHastaUnaAltura.altura p l i)
    le_rfl).mp r
  obtain ⟨j,d,c,b,e⟩ := quita (periodo y)
  exact a (corto p ⟨j,d,c,b.trans t,e⟩)

end CodexBUnPlazoMasCorto
#print axioms CodexBUnPlazoMasCorto.copia
#print axioms CodexBUnPlazoMasCorto.vuelve
#print axioms CodexBUnPlazoMasCorto.dos
#print axioms CodexBUnPlazoMasCorto.exacto
#print axioms CodexBUnPlazoMasCorto.excepcion

