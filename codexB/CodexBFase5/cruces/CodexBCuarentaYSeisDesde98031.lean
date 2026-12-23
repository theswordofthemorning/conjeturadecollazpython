import CodexBTestigoDeUnaSubida

/- Codex B · R242. Un prefijo genuino del padre 98031 que
   agota las 46 posiciones permitidas por la lectura de tres
   letras. La hipótesis de mínimo se verifica sólo en el tramo. -/
namespace CodexBCuarentaYSeisDesde98031
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo cuenta)
open CodexBSaldoDeLosPrefijos (marca letra)
open CodexBTestigoDeUnaSubida (lee_marca Hallazgo)
open CodexBMismoDibujoMasArriba (Plazo)
set_option maxHeartbeats 108000000
set_option maxRecDepth 50000

def w := 820801279040443809519
def x := 1846802877840998571419
def y := 3245784942556429299431

theorem padre : viajero w ∧ w=98031+589824*1391603731012037 ∧
    iterar 2 w=x ∧ Sitio x := by
  unfold viajero Sitio
  decide +kernel

theorem se_mantiene : ∀ i : Fin 49, x≤U^[i.val] x := by decide +kernel

theorem sin_par : ∀ i j : Fin 46, i.val<j.val →
    marca x 2 i.val=marca x 2 j.val → U^[j.val] x≤U^[i.val] x := by decide +kernel

theorem regresa : U^[46] x=y ∧ x<y ∧ marca x 2 0=marca x 2 46 ∧
    tiempo x 46=61 ∧ cuenta x 46=39 := by decide +kernel

theorem uno : iterar 401 w=1 ∧ iterar 400 w≠1 ∧ iterar 399 w≠1 := by decide +kernel

attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes U

theorem exacto : Hallazgo x 2 46 ∧ ¬Plazo x 2 45 := by
  obtain ⟨e,a,m,f,g⟩ := regresa
  constructor
  · have t : Dibujo x (U^[46] x) 2 := lee_marca (by decide) m
    refine ⟨0,46,by decide,⟨by decide,t,e.symm ▸ a⟩,?_⟩
    change 2^tiempo x 46<3^cuenta x 46
    rw [f,g];decide
  rintro ⟨i,d,k,l,h,z⟩
  rw [←Function.iterate_add_apply,add_comm d] at h z
  have u (n : ℕ) (v : n≤2) : letra x (i+n)=letra x (i+d+n) := by
    have r := h n v
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
        add_comm n i,add_comm n (i+d)] at r
    exact r
  have q := u 0 (by decide)
  rw [add_zero,add_zero] at q
  have r : marca x 2 i=marca x 2 (i+d) := by
    rw [marca,marca,q,u 1 (by decide),u 2 le_rfl]
  exact z.not_ge (sin_par ⟨i,by omega⟩ ⟨i+d,by omega⟩ (by dsimp;omega) r)

end CodexBCuarentaYSeisDesde98031
#print axioms CodexBCuarentaYSeisDesde98031.padre
#print axioms CodexBCuarentaYSeisDesde98031.se_mantiene
#print axioms CodexBCuarentaYSeisDesde98031.sin_par
#print axioms CodexBCuarentaYSeisDesde98031.regresa
#print axioms CodexBCuarentaYSeisDesde98031.uno
#print axioms CodexBCuarentaYSeisDesde98031.exacto

