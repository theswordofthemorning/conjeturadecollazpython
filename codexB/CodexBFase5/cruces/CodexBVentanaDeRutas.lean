import CodexBTechoDeLaCuenta

/- Codex B · Traslación de la ventana de observación.
   El límite inferior puede ser tan grande como se quiera. -/
namespace CodexBVentanaDeRutas
open CodexBArranque CodexBCuentaAmbosSentidos CodexBCambioDeBase
open CodexBCubiertasDeFila CodexBDosRestosDeFila CodexBFilasPorClase
open CodexBRecurrenciaDeUves CodexBCuentaEnUnaVuelta
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes filas
variable {i n b x y r s u k : ℕ} {P0 : ℕ → Prop} {m : Fila}

def ancho (n : ℕ) := 589824*2^(14*n)
def alto (n : ℕ) := 589824*3^altura n

theorem mod_fila (a : Padre r) (h : u<b) (x : ℕ) :
    (∃ k, x=P r (u+b*k)) ↔ x%(589824*b)=P r u := by
  have h0 : P r u<589824*b := (resta (CodexBTachaPadres.padres.2 _ a).2 _ _).mpr h
  have e (k : ℕ) : P r (u+b*k)=P r u+589824*b*k := by simp only [P,mul_add,add_assoc,mul_assoc]
  simp only [e]
  constructor
  · rintro ⟨k,rfl⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  intro g
  exact ⟨x/(589824*b),by rw [←g,Nat.mod_add_div]⟩

theorem salida_fija (p : m∈filas toda n i) (g : x ≡ y [MOD ancho n]) :
    sale m x ↔ sale m y := by
  obtain ⟨r,L⟩ := m
  obtain ⟨s,_,u,l,v,_,e⟩ := lineal p
  have w (z : ℕ) : sale (r,L) z ↔ z%ancho n=P r u := by
    rw [ancho,←mod_fila (datos p).1 l]
    simp only [sale,e]
    exact ⟨fun ⟨_,k,h,_⟩=>⟨k,h⟩,fun ⟨k,h⟩=>⟨_,k,h,rfl⟩⟩
  rw [w,w,show x%ancho n=y%ancho n from g]

theorem llegada_fija (p : m∈filas toda n i) (g : x ≡ y [MOD alto n]) :
    llega m x ↔ llega m y := by
  obtain ⟨r,L⟩ := m
  obtain ⟨s,a,u,_,v,l,e⟩ := lineal p
  have d : 589824*3^CodexBFilasDeLectura.total L ∣ alto n :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (precio p).2)
  have w (z : ℕ) : llega (r,L) z ↔ z%(589824*3^CodexBFilasDeLectura.total L)=P s v := by
    rw [←mod_fila a l]
    simp only [llega,e]
    exact ⟨fun ⟨_,k,_,h⟩=>⟨k,h⟩,fun ⟨k,h⟩=>⟨_,k,rfl,h⟩⟩
  rw [w,w,show x%_=y%_ from g.of_dvd d]

theorem ida_fija (g : x ≡ y [MOD ancho n]) : parte n x ↔ parte n y := by
  change (∃ i, va n i x) ↔ (∃ i, va n i y)
  simp only [por_inicio]
  exact exists_congr (fun _=>exists_congr (fun _=>and_congr_right
    (fun p=>salida_fija p g)))

theorem vuelta_fija (g : x ≡ y [MOD alto n]) : recibe n x ↔ recibe n y := by
  change (∃ i, viene n i x) ↔ (∃ i, viene n i y)
  simp only [por_fin]
  exact exists_congr (fun _=>exists_congr (fun _=>and_congr_right
    (fun p=>llegada_fija p g)))

noncomputable def ventana (P0 : ℕ → Prop) (s k : ℕ) :=
    conjunto (fun i=>P0 (s+i)) k

theorem traslada (a : 0<b) (l : k≤b)
    (e : ∀ {x y : ℕ}, x ≡ y [MOD b] → (P0 x ↔ P0 y)) (s : ℕ) :
    (ventana P0 s k).card≤(conjunto P0 b).card := by
  apply Finset.card_le_card_of_injOn (fun i=>(s+i)%b)
  · intro t h
    exact CodexBCuentaEnUnaVuelta.pertenece.mpr ⟨Nat.mod_lt _ a,
      (e (show (s+t) ≡ (s+t)%b [MOD b] by exact (Nat.mod_mod _ _).symm)).mp
        (CodexBCuentaEnUnaVuelta.pertenece.mp h).2⟩
  intro t g j h f
  have m : t%b=j%b := Nat.ModEq.add_left_cancel (Nat.ModEq.refl s) f
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (CodexBCuentaEnUnaVuelta.pertenece.mp g).1 l),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (CodexBCuentaEnUnaVuelta.pertenece.mp h).1 l)] at m

theorem caben (h : k≤ancho n) (s : ℕ) :
    (ventana (parte n) s k).card≤6800*secuencia 1 n := by
  have e := salida n 1
  rw [binario,mul_one,mul_one] at e
  exact (traslada (P0:=parte n) (by unfold ancho;positivity) h ida_fija s).trans e.le

end CodexBVentanaDeRutas
#print axioms CodexBVentanaDeRutas.ida_fija
#print axioms CodexBVentanaDeRutas.vuelta_fija
#print axioms CodexBVentanaDeRutas.traslada
#print axioms CodexBVentanaDeRutas.caben
