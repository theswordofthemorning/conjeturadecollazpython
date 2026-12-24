import CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos

/- Codex B · R1700 · Avocetas. Cada amplitud racional de fases mayor que uno y a lo sumo tres admite dos fracciones con sus factores estrictamente dentro y el producto en la frontera o fuera. -/
namespace CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda hay_giro)
open CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos (cota_simple bajos tope_uno tope_dos)

structure Ajuste (ω : ℚ) (a r b s : ℕ) : Prop where
  par : Par a r b s
  sube : factor a r<ω
  baja : inverso b s<ω
  ambos : ω≤factor a r*inverso b s

theorem corto (p : 1<ω) :
    ∃N,∀a r b s,Par a r b s → (ω≤factor a r ∨ ω≤ inverso b s) → a+b<N := by
  obtain ⟨k,e⟩ := pow_unbounded_of_one_lt 3 p
  have l : (1:ℚ)<1+1/2^k := by
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨d,g⟩ := pow_unbounded_of_one_lt 3 l
  refine ⟨k+d,fun a r b s h t=>?_⟩
  obtain ⟨u,v⟩ := bajos h
  rcases t with z|z
  · have f := cota_simple p e z u
    have := cota_simple l g (tope_dos h f.le) v
    omega
  have f := cota_simple p e z v
  have := cota_simple l g (tope_uno h f.le) u
  omega

theorem busca (t : ∀a r b s,Par a r b s → (ω≤factor a r ∨ ω≤ inverso b s) → a+b<N)
    (h : Par a r b s) (g : ω≤factor a r*inverso b s) (l : N≤a+b+n) :
    ∃c u d v,Ajuste ω c u d v := by
  induction n generalizing a r b s with
  | zero =>
    exact ⟨a,r,b,s,h,lt_of_not_ge (fun e=>by have := t a r b s h (.inl e);omega),
      lt_of_not_ge (fun e=>by have := t a r b s h (.inr e);omega),g⟩
  | succ n ih =>
    by_cases w : ω≤factor a r ∨ ω≤ inverso b s
    · obtain ⟨c,u,d,v,p,r₁,s₁⟩ := hay_giro h w
      exact ih p s₁ (by omega)
    push Not at w
    exact ⟨a,r,b,s,h,w.1,w.2,g⟩

theorem consigue (p : 1<ω) (q : ω≤3) : ∃a r b s,Ajuste ω a r b s := by
  obtain ⟨N,t⟩ := corto p
  have g : ω≤factor 1 0*inverso 1 1 := q.trans_eq (by norm_num [inverso,factor])
  exact busca t inicio g (n:=N) (by omega)

end CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo
#print axioms CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo.corto
#print axioms CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo.busca
#print axioms CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo.consigue
