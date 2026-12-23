import CodexBGruposEnCadaFecha

/- Codex B · Agrupación exacta de clases por el calendario de
   cobertura. El peso del prefijo es invariante completo si h y q
   están fijos. Incluso se permite variar la profundidad binaria. -/
namespace CodexBSeisCalendarios
open Reinicios (peso)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B C)
open CodexBPesoNecesario (Estable)
open CodexBPesoDeCadaResiduo (estableEn)
open CodexBGruposEnCadaFecha (agrupa)
open CodexBVentanaTernaria (largo)
attribute [local irreducible] Salidas.T Salidas.iterar peso
variable {K d D h q a b L p v : ℕ}
set_option maxHeartbeats 1900000

def calendario (d h q b K L : ℕ) := imagen b (B d h q) (d+L) K=destinos

theorem recorta (l : 0<q) (o : Nat.Coprime 2 q) (t : 0<K)
    (e : Estable (B v h q) K) (w : p<v) :
    0<K-(v-p) ∧ Estable (B p h q) (K-(v-p)) := by
  obtain ⟨m,u⟩ := (CodexBSuficienciaDeLasSumas.criterio l o t).mp e
  have r : 0<K-(v-p) := by omega
  refine ⟨r,(CodexBSuficienciaDeLasSumas.criterio l o r).mpr ⟨by omega,?_⟩⟩
  rw [show K-(v-p)-p=K-v by omega]
  intro z y
  obtain ⟨A,g,s⟩ := u z y
  exact ⟨A,g,s.of_dvd (mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega : (K-(v-p))+h≤K+h)) (dvd_refl q))⟩

theorem separa (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (w : p<v) (h : ℕ) :
    ∃ K, 0<K ∧ Estable (B p h q) K ∧ ¬Estable (B v h q) K := by
  obtain ⟨K,m,_,t⟩ := CodexBMonotoniaDeRelojes.umbral l o c v h
  have e := fun k g=> (CodexBMonotoniaDeRelojes.una (K:=k) (M:=B v h q) g).trans (t _ g)
  obtain ⟨a,b⟩ := recorta l o (by omega : 0<K) ((e _ (by omega)).mpr le_rfl) w
  exact ⟨_,a,b,fun g=>by have := (e _ a).mp g;omega⟩

theorem tardio (d h q b K : ℕ) :
    estableEn b (B d h q) K ↔ ∃ n, ∀ L≥n, calendario d h q b K L := by
  constructor
  · rintro ⟨n,t⟩
    exact ⟨n,fun L u=>t _ (u.trans (Nat.le_add_left _ _))⟩
  rintro ⟨n,t⟩
  refine ⟨d+n,fun N u=>?_⟩
  rw [show N=d+(N-d) by omega]
  exact t _ (by omega)

theorem completo (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (f : b<B d h q) (g : a<B D h q) :
    (∀ K, 0<K → ∀ L, calendario d h q b K L ↔ calendario D h q a K L) ↔
      peso d b=peso D a := by
  refine ⟨?_,fun e _ t _=>agrupa l o t f g e⟩
  intro e
  have m : ∀ K, 0<K → (Estable (B (peso d b) h q) K ↔ Estable (B (peso D a) h q) K) := by
    intro K t
    rw [←CodexBPesoDeCadaResiduo.criterio l o t f,
      ←CodexBPesoDeCadaResiduo.criterio l o t g,tardio,tardio]
    simp only [e K t]
  rcases lt_trichotomy (peso d b) (peso D a) with u|u|u
  · obtain ⟨_,t,v,w⟩ := separa l o c u h
    exact False.elim (w ((m _ t).mp v))
  · exact u
  obtain ⟨_,t,v,w⟩ := separa l o c u h
  exact False.elim (w ((m _ t).mpr v))

theorem fecha (f : b<B d h 1) (L : ℕ) :
    calendario d h 1 b (peso d b+1) L ↔ largo (peso d b+h)≤L := by
  let p := peso d b
  have t : 2^p-1<B p h 1 := by
    have e := Nat.le_mul_of_pos_right (2^p) (by positivity : 0<3^h*1)
    have : 0<2^p := by positivity
    unfold B;omega
  have g := CodexBRelojOptimo.unos p
  unfold calendario
  rw [agrupa (by decide) (by decide) (by omega : 0<peso d b+1) f t
    (show peso d b=peso p (2^p-1) from g.symm)]
  exact ⟨fun e=>CodexBFechaAlPesoMinimo.fuerza g e,
    fun u=>CodexBFechaAlPesoMinimo.suficiente u _ t⟩

end CodexBSeisCalendarios
#print axioms CodexBSeisCalendarios.recorta
#print axioms CodexBSeisCalendarios.separa
#print axioms CodexBSeisCalendarios.tardio
#print axioms CodexBSeisCalendarios.completo
#print axioms CodexBSeisCalendarios.fecha
