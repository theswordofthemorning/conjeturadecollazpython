/- Rutas con fechas relativas y margen para el último tramo sin sesgo. -/
import RelojSesgado
namespace PlazoSesgado

-- Al usar B bits, se llega al mismo momento relativo en los tres sitios.
theorem fechas {s d a B : Nat} (r : s=d+a+1) (h : s≤B) :
    B-(d+1)=a+(B-s) ∧ B-d=a+1+(B-s) := by omega

-- Un plazo común a las primeras rutas. El presupuesto adicional se reparte
-- entre prolongar el sitio y ampliar el número de índices.
theorem comun {B H u v d : Nat} (e : H+u+v+1≤B) (l : d≤v) :
    H+u≤B-(d+1) ∧ H+u≤B-d := by omega

theorem margen :
    4*19*128000=23*38409*11+10523 ∧
    1000*50000*40000 > 39049*50000*1000 + 15*79249*40000 := by
  decide +kernel

-- Para p(η)=(η/L−0,016)/(η−0,016), evaluar los extremos.
theorem sesgo :
    (16*100000+960*62477)*79249 < 976*100000*50000 ∧
    (640*100000+38409*62479)*79247 > 39049*100000*50000 ∧
    5*79249 < 8*50000 := by decide +kernel

theorem entropia :
    10000^10000 > 2^9545 * 6248^6248 * 3752^3752 ∧
    96*9545>916300 := by decide +kernel

#print axioms fechas
#print axioms comun
#print axioms margen
#print axioms sesgo
#print axioms entropia
end PlazoSesgado
