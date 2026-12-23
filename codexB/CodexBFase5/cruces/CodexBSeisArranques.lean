import CodexBCuatroPasosDeUve

/- Codex B · R196. Los seis dibujos de subida son exactos.
   Si alguno se repite arbitrariamente tarde en una trayectoria,
   ésta evita el 1. En la otra dirección cada cola tiene un mínimo. -/
namespace CodexBSeisArranques
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene Dibujo)
open CodexBRetornoDeLetras (sitio)
open CodexBCuatroPasosDeUve
open CodexBCircuitoQueInsiste (Frecuente Cola fija acaba)
open CodexBDosDibujosDeAscenso (marca total desde_abajo)
open IgualdadIdentitaria (Identicos identicos_trans)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y w n i j N : ℕ}
set_option maxHeartbeats 1500000
open scoped Classical

theorem sube (p : Sitio x) (a : Activa x) (b : lee (U x)=.D) : 2*U x=3*x+1 := by
  rcases activa p a with ⟨_,t⟩|⟨q,_⟩
  · exact t
  simp [Dos,Baja,b] at q

theorem guarda (p : Sitio x) (a : Activa x) : 3*x+2≤4*U x := by
  rcases activa p a with ⟨_,t⟩|⟨_,t⟩ <;> omega

theorem exacto (p : Sitio x) (a : 2<x) : Cuatro x ↔ Patron x := by
  refine ⟨necesaria p a,?_⟩
  rintro ⟨u,b,g⟩
  have s := sube p u b
  have q := sitio p
  have r := sitio q
  have t := sitio r
  have k := guarda q (.inr b)
  rcases g with ⟨e,f⟩|⟨e,f⟩
  · have l := sube q (.inr b) e
    have v := guarda r (.inr e)
    have z := guarda t f
    unfold Cuatro
    omega
  have l := sube r (.inl e) f
  have z := guarda t (.inr f)
  unfold Cuatro
  omega

theorem fondo (w N : ℕ) : ∃ i, N ≤ i ∧ ∀ j, N≤j → U^[i] w≤U^[j] w := by
  have g : ∃ z, z∈Cola w N := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨i,h,e⟩ := Nat.find_spec g
  exact ⟨i,h,fun j t=>by rw [e];exact Nat.find_min' g ⟨j,t,rfl⟩⟩

theorem valle (p : Sitio w) (e : ¬Identicos w 1) (N : ℕ) :
    ∃ i, N ≤ i ∧ Patron (U^[i] w) ∧ 0<marca (U^[i+1] w) ∧
      ∀ n, 401*n≤1636*(total (U^[i] w) n+4) := by
  obtain ⟨i,a,t⟩ := fondo w N
  have r (n : ℕ) : U^[i] w≤U^[n] (U^[i] w) := by
    rw [←Function.iterate_add_apply];exact t _ (by omega)
  have q := mantiene p i
  have g : ¬Identicos (U^[i] w) 1 := fun h=>e (identicos_trans (CodexBCincoPosiciones.mismo _ i) h)
  have l : 2<U^[i] w := by
    have := CodexBPendienteDeLosSitios.suelo (CodexBInduccionEnCincoLetras.positivo q) g
    omega
  have b : Cuatro (U^[i] w) := ⟨r 1,r 2,r 3,r 4⟩
  refine ⟨i,a,(exacto q l).mp b,?_,fun n=>?_⟩
  · rw [Function.iterate_succ_apply'];exact marca_siguiente q l b
  have := desde_abajo q g (r n)
  omega

theorem insiste (p : Sitio w) : ¬Identicos w 1 ↔ ∃ x, Patron x ∧ Frecuente w x 3 := by
  constructor
  · intro e
    obtain ⟨N,h⟩ := fija p 3
    obtain ⟨i,g,a,_⟩ := valle p e N
    exact ⟨_,a,h _ ⟨i,g,rfl⟩⟩
  rintro ⟨x,⟨_,d,_⟩,f⟩ e
  obtain ⟨N,h⟩ := acaba p e
  obtain ⟨i,g,t⟩ := f N
  have u := t 1 (by decide)
  rw [h i g] at u
  change lee (U x)=lee (U 2) at u
  rw [CodexBInduccionEnCincoLetras.dos.2,d] at u
  exact absurd u (by decide +kernel)

theorem dos_marcas (p : Sitio w) :
    ¬Identicos w 1 ↔ ∀ N, ∃ i, N ≤ i ∧ 0<marca (U^[i] w) := by
  constructor
  · intro h N
    obtain ⟨i,g,_,v,_⟩ := valle p h N
    exact ⟨i+1,by omega,v⟩
  intro t e
  obtain ⟨N,h⟩ := acaba p e
  obtain ⟨i,g,u⟩ := t N
  rw [h i g] at u
  exact absurd u (by decide +kernel)

end CodexBSeisArranques
#print axioms CodexBSeisArranques.exacto
#print axioms CodexBSeisArranques.fondo
#print axioms CodexBSeisArranques.valle
#print axioms CodexBSeisArranques.insiste
#print axioms CodexBSeisArranques.dos_marcas
