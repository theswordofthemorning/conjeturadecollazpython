import CodexBFiltroInverso

/- Codex B · Los cuatro viajeros de las parejas de V y las seis
   subfamilias de padres. Verificar los dos mínimos en el núcleo. -/
namespace CodexBCertificadoMinimos
open CodexBPrecioInverso CodexBFiltroInverso CodexBPendientesImpares
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

theorem corto : forma 1 7 9=(11,3^3) ∧ Domina 7 18 0 3 11 := by
  exact ⟨by decide +kernel,(exacto (by decide)).mp (by decide +kernel)⟩

theorem largo : forma 65 94959 9=(22812392,3^48) ∧
    Domina 94959 (9*2^65) 0 48 22812392 := by
  exact ⟨by decide +kernel,(exacto (by decide)).mp (by decide +kernel)⟩

end CodexBCertificadoMinimos
#print axioms CodexBCertificadoMinimos.corto
#print axioms CodexBCertificadoMinimos.largo
