import CodexBAlturaDeUnGrupo

/- Codex B · Todos los caminos que terminan en el mismo viajero.
   Un resto certifica las listas presentes y las ausentes a la vez. -/
namespace CodexBPerfilDeUnGrupo
open CodexBAlturaDeUnGrupo CodexBTextoDeUves CodexBLecturaUnica
open CodexBCuentaAmbosSentidos CodexBVentanaDeRutas CodexBFilasPorClase
open CodexBComponenteIlimitada (terminal)
open CodexBCambioDeBase (altura)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes filas
variable {x y z w h n : ℕ} {L : List Pieza}

def D (h : ℕ) := 589824*2^28*3^altura (h+2)
def admite (z : ℕ) (L : List Pieza) := ∃ x, lee L x z

structure Mismo (z w : ℕ) : Prop where
  padre : z%589824=w%589824
  final : terminal z ↔ terminal w
  textos : ∀ L, admite z L ↔ admite w L

theorem positivo (h : ℕ) : 0<D h := by unfold D;positivity

theorem bits (g : z ≡ w [MOD D h]) (l : n≤2) : z ≡ w [MOD ancho n] := by
  apply g.of_dvd
  exact dvd_trans (Nat.mul_dvd_mul_left 589824 (pow_dvd_pow 2 (by omega : 14*n≤28)))
    (dvd_mul_right _ _)

theorem tritos (g : z ≡ w [MOD D h]) (l : n≤h+2) : z ≡ w [MOD alto n] := by
  apply g.of_dvd
  exact Nat.mul_dvd_mul (dvd_mul_right 589824 _)
    (pow_dvd_pow 3 (show altura n≤altura (h+2) by unfold altura;omega))

theorem acota (g : z ≡ w [MOD D h]) : tope h z ↔ tope h w := by
  rw [dos_huecos,dos_huecos,vuelta_fija (tritos g (by omega : h+1≤h+2)),
    vuelta_fija (tritos g (le_refl (h+2)))]

theorem traslada (g : z ≡ w [MOD alto (largo L)]) (e : lee L x z) : admite w L := by
  by_cases a : L=[]
  · subst L;exact ⟨w,rfl⟩
  have p := ((CodexBFilasDeLectura.cadena a e).padres e).1
  have f : (x%589824,lista L)∈filas toda (largo L) (x%589824%9) := by
    apply pertenece.mpr
    refine ⟨CodexBInventarioDePesos.clase.mpr ⟨p.1,rfl⟩,?_⟩
    have b := CodexBPalabrasReales.recobra (a:=toda) p (completa L)
      ((conserva _ _ _).mpr e) rfl
    rwa [suma] at b
  obtain ⟨u,_,a⟩ := (llegada_fija f g).mp ⟨x,p,(conserva _ _ _).mpr e⟩
  exact ⟨u,(conserva _ _ _).mp a⟩

theorem solo (t : tope h z) (g : z ≡ w [MOD D h]) (a : admite z L) : admite w L := by
  obtain ⟨x,e⟩ := a
  exact traslada (tritos g (le_trans (t _ _ (CodexBRutaAbierta.abre e)) (by omega))) e

theorem igual (t : tope h z) (g : z ≡ w [MOD D h]) : Mismo z w := by
  refine ⟨g.of_dvd (dvd_trans (dvd_mul_right 589824 (2^28)) (dvd_mul_right _ _)),?_,
    fun _=>⟨solo t g,solo ((acota g).mp t) g.symm⟩⟩
  rw [dos_salidas,dos_salidas,ida_fija (bits g (by decide : 1≤2)),ida_fija (bits g le_rfl)]

theorem copia (z k : ℕ) : Mismo z (z+D (techo z)*k) :=
  igual (logaritmo z) (Nat.add_mul_mod_self_left _ _ _).symm

end CodexBPerfilDeUnGrupo
#print axioms CodexBPerfilDeUnGrupo.acota
#print axioms CodexBPerfilDeUnGrupo.traslada
#print axioms CodexBPerfilDeUnGrupo.igual
#print axioms CodexBPerfilDeUnGrupo.copia
