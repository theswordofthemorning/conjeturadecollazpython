import CodexBTrasladoDelContactoAparente

/- Codex B · R328. Un mismo ancho para todas las subfamilias de un nivel. Lecturas iguales y ninguna reunión en toda la ventana. Tiempo y peso sincronizados. -/
namespace CodexBFalsasUvesEnTodosLosPadres
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBDosRamasQueSubenJuntas (ala natural tipo inicial primer_paso tramo cifra_d disjuntas)
open CodexBNingunMargenConstante (eleva)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta)
open Salidas (T iterar sumar)
open CodexBEncuentroTrasElAscenso (pareja)
open CodexBTriangulacionDeTodasLasRamas (Ve Alcanza)
open CodexBMismoViajeEnCincoLetras (visita identidad)
open CodexBPalabrasDeCincoLetras (avanza)
open IgualdadIdentitaria (Identicos)
open CodexBRelojDeLosTres (recorta)
open CodexBEncuentroTrasElAscenso (doble cuatro)
open CodexBDosRamasQueSubenJuntas (asciende)
open CodexBElGiroDeCuarentaYSiete (rama eleva_menos sube dos)
open CodexBElPasoALaRacha (DosTramos impide)
open CodexBUnaVentanaConReunionFalsa (ventanas tam)
open CodexBEncuentroDieciseis (viajero)
open CodexBRetornoDeLetras (comun)
open CodexBImagenExacta (imagen destinos iguales)
open CodexBSinRadioDeEncuentro (acota)
open Reinicios (peso)
open CodexBTrasladoDelContactoAparente (pasa origenes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z p a b c n i j k r w t M K N : ℕ}
set_option maxHeartbeats 2300000

def Falsa (a b M N K w c B : ℕ) :=
    ∃ x y i j, B<x ∧ x<2^w ∧ B<y ∧ y<2^w ∧
    viajero x ∧ viajero y ∧ x%M=a ∧ y%M=b ∧ peso N x=K ∧ peso N y=K ∧
    i≤N ∧ j≤N ∧ tiempo (iterar 2 x) i+2=N ∧ tiempo (iterar 2 y) j+2=N ∧
    Igual (U^[i] (iterar 2 x)) (U^[j] (iterar 2 y)) (w+c) ∧
    Ve (iterar 2 x) (iterar 2 y) (w+c) ∧ ¬Alcanza (iterar 2 x) (iterar 2 y) (w+c)

theorem talla {B : ℕ} (u : B+N≤p) (l : 2^(p+5)≤z) (h : z<2^(p+9))
    (g : x≤2^N*z) (v : z≤2^N*x) : B<x ∧ x<2^(N+(p+9)) := by
  have a : 2^N*B<2^(p+5) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n:=B)) (Nat.two_pow_pos N))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add 2 N]
  exact ⟨(Nat.mul_lt_mul_left (Nat.two_pow_pos N)).mp (a.trans_le (l.trans v)),
    g.trans_lt (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos N))⟩

theorem todas (p₀ : 0<M) (m : 589824∣M) :
    ∃ K N, 2≤N ∧ ∀ c B : ℕ, ∃ w>B, N≤w ∧
      ∀ a<M, ∀ b<M, viajero a → viajero b → Falsa a b M N K w c B := by
  obtain ⟨K,h⟩ := iguales p₀
  obtain ⟨n,g⟩ := h K le_rfl
  let N := n+2
  have u : 2≤N := by unfold N;omega
  have l : n≤N := by unfold N;omega
  refine ⟨K,N,u,?_⟩
  intro c B
  obtain ⟨p,f,s,t,z,r⟩ := ventanas (N+c+N) (B+N)
  let w := N+(p+9)
  have eq : p+9+(N+c+N)=w+c+N := by unfold w;omega
  rw [eq] at z r
  refine ⟨w,by unfold w;omega,by unfold w;omega,?_⟩
  intro a e b d v q
  obtain ⟨x,i,tx,_,x₀,x₁,_,x₂,x₃,x₄,x₅,x₆⟩ := origenes (g N l _ e) m v u s
  obtain ⟨y,j,ty,_,y₀,y₁,_,y₂,y₃,y₄,y₅,y₆⟩ := origenes (g N l _ d) m q u t
  obtain ⟨e₁,e₂,e₃,e₄⟩ := tam p
  have t₁ := talla f ((Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : p+5≤p+8)).trans e₁) e₂ x₅ x₆
  have t₂ := talla f e₃ (e₄.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : p+6≤p+9))) y₅ y₆
  rw [←x₄,←y₄] at z r
  exact ⟨x,y,i,j,t₁.1,t₁.2,t₂.1,t₂.2,tx,ty,x₀,y₀,x₁,y₁,x₂,y₂,x₃,y₃,
    fun i₀ b₀=>z i₀ (by omega),pasa x₂ y₂ (by unfold w;omega) z r⟩

end CodexBFalsasUvesEnTodosLosPadres
#print axioms CodexBFalsasUvesEnTodosLosPadres.talla
#print axioms CodexBFalsasUvesEnTodosLosPadres.todas
