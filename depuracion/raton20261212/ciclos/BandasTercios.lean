/- Aproximación unilateral para la longitud de un tercio. -/
import BandasMitad
import RazonTercios
namespace Camaleonas
open Real

set_option maxHeartbeats 1200000 in
theorem bandas_tercios (l q : ℕ) (hp : 0<brechaCiclo (3*l) q) :
    (l<2^64 → 25/10^21≤brechaCiclo (3*l) q) ∧
    (l<topeTercios → 45/10^20≤brechaCiclo (3*l) q) ∧
    (l<630118245525664765 → 17/10^19≤brechaCiclo (3*l) q) ∧
    (l<68915190853568049 → 170/10^19≤brechaCiclo (3*l) q) := by
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    apply le_trans _ (vecino_bloques (a:=2451557791249091011) (b:=4640282259296926456)
      (c:=38594806414459791411) (d:=73051835100639662947)
      (by decide) (by decide) (by decide) (Or.inl (by omega)) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    unfold topeTercios at h
    apply le_trans _ (vecino_bloques (a:=630118245525664765) (b:=1192681048111160349)
      (c:=1821439545723426246) (d:=3447601211185766107)
      (by decide) (by decide) (by decide) (Or.inl (by omega)) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    apply le_trans _ (vecino_bloques (a:=68915190853568049) (b:=130441933147714940)
      (c:=561203054672096716) (d:=1062239114963445409)
      (by decide) (by decide) (by decide) (Or.inl (by omega)) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    apply le_trans _ (vecino_bloques (a:=59033663010015725) (b:=111738283365989051)
      (c:=9881527843552324) (d:=18703649781725889)
      (by decide) (by decide) (by decide) (Or.inl (by omega)) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith

#print axioms vecino_bloques
#print axioms bandas_tercios
end Camaleonas
