import CodexBDensidadDeLaBanda
import CodexBHistoriaEnTritos
import CodexBPadresAltos

/- Codex B · Ley de una prueba detenida tras cualquier selección
   de la historia de los dos relojes hasta la fecha de partida.
   No se supone que un viajero acabe bajando. -/
namespace CodexBBandaTrasElReloj
open Filter Topology
open CodexBArranque (Padre P rasgo)
open CodexBResiduoTrazo (modulo)
open CodexBProlongaLaAltura (altas hereda)
open CodexBDecisionDeLaBanda (usa)
open CodexBRelojSinCota (vista)
open CodexBMediaComun (media)
open CodexBMezclaTernaria (Ternario ComunTres aproxima uniforme producto)
open CodexBLeyDeUnaTabla (freq junta)
open CodexBLeyUniformeDatos (Ley existe)
open CodexBHistoriaEnTritos (historia Historia pasado)
open CodexBDiscrepancia (sobre)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {r j h : ℕ}
set_option maxHeartbeats 1600000

def ahora (r j h t : ℕ) := usa j (r+modulo j h*t)

theorem tritos (v : altas j r) (h : ℕ) : ComunTres (ahora r j h) (1/32) := by
  intro s k
  have e : sobre (ahora r j h) s (3^k)=ahora (r+modulo j h*s) j (h+k) := by
    funext i
    unfold sobre ahora modulo
    rw [pow_add]
    congr 1
    ring
  rw [e]
  exact CodexBDensidadDeLaBanda.limite _ _ _ (hereda v h s)

theorem separa {α : Type} {f : ℕ → α} (g : Ternario f) (v : altas j r) (h : ℕ) :
    ∃ δ, Ley f δ ∧
      (∀ ε : ℝ, 0<ε → ∀ᶠ N in atTop, ∀ A, |junta f (ahora r j h) A N-1/32*δ A|<ε) ∧
      ∀ A, Tendsto (junta f (ahora r j h) A) atTop (𝓝 (1/32*δ A)) := by
  obtain ⟨δ,t⟩ := existe (aproxima g)
  exact ⟨δ,t,fun _ e=>uniforme g t (tritos v h) (by norm_num) (by norm_num) e,
      producto g t (tritos v h) (by norm_num) (by norm_num)⟩

theorem cualquiera (v : altas j r) (h : ℕ) :
    ∃ δ, Ley (historia r j h) δ ∧
      (∀ ε : ℝ, 0<ε → ∀ᶠ N in atTop, ∀ A,
        |junta (historia r j h) (ahora r j h) A N-1/32*δ A|<ε) ∧
      ∀ A, Tendsto (junta (historia r j h) (ahora r j h) A) atTop (𝓝 (1/32*δ A)) :=
  separa (pasado r j h) v h

def espera (r j h t : ℕ) := ¬vista (r+modulo j h*t) j

theorem tras (v : altas j r) (h : ℕ) :
    ∃ ρ : ℝ, Tendsto (media (espera r j h)) atTop (𝓝 ρ) ∧
      Tendsto (media (fun t=>espera r j h t ∧ ahora r j h t)) atTop (𝓝 (ρ/32)) := by
  obtain ⟨δ,t,_,g⟩ := cualquiera v h
  let A : Historia → Prop := fun f=>¬(f j).1
  have e : CodexBLeyDeUnaTabla.dato (historia r j h) A=espera r j h := by
    funext x
    simp only [CodexBLeyDeUnaTabla.dato,A,historia,CodexBHistoriaEnTritos.lee,
      CodexBRelojesComoDatos.datos,min_self,espera]
  have p := t A
  have q := g A
  rw [freq,e] at p
  rw [junta,e,show 1/32*δ A=δ A/32 by ring] at q
  exact ⟨_,p,q⟩

theorem proporcion (v : altas j r) (h : ℕ) {ρ : ℝ}
    (e : Tendsto (media (espera r j h)) atTop (𝓝 ρ)) (l : 0<ρ) :
    Tendsto (fun N=>media (fun t=>espera r j h t ∧ ahora r j h t) N /
      media (espera r j h) N) atTop (𝓝 (1/32)) := by
  obtain ⟨μ,d,g⟩ := tras v h
  obtain rfl := tendsto_nhds_unique e d
  have t := g.div e l.ne'
  rw [show ρ/32/ρ=1/32 by field_simp] at t
  exact t

theorem padre (p : Padre r) :
    ∃ ρ : ℝ, Tendsto (media (fun t=>¬vista (P r t) 16)) atTop (𝓝 ρ) ∧
      Tendsto (media (fun t=>¬vista (P r t) 16 ∧ usa 16 (P r t)))
        atTop (𝓝 (ρ/32)) :=
  tras (r:=r) (j:=16) (rasgo (CodexBPadresAltos.todas p)).2.2.1 2

end CodexBBandaTrasElReloj
#print axioms CodexBBandaTrasElReloj.tritos
#print axioms CodexBBandaTrasElReloj.cualquiera
#print axioms CodexBBandaTrasElReloj.tras
#print axioms CodexBBandaTrasElReloj.proporcion
#print axioms CodexBBandaTrasElReloj.padre
