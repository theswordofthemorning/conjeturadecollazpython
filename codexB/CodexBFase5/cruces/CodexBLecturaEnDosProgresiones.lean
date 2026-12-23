import CodexBImagenExacta

/- Codex B · Los dos brazos pueden elegirse en progresiones distintas.
   Se trasladan los dos relojes y se conserva la respuesta exacta a
   cualquier consulta de coordenadas, incluso una respuesta negativa. -/
namespace CodexBLecturaEnDosProgresiones
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBImagenExacta (Envio copias)
open CodexBCualquierProgresion (sub)
open CodexBCartografia
open CodexBIgualdadDeFilas (mismaFila coincide)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a b m n N K P Q w v : ℕ} {X Y : ℕ → ℕ}
set_option maxHeartbeats 1300000

theorem ajusta (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n) (u : Coordenadas) :
    ∃ N K P Q X Y, Envio a m N P X ∧ Envio b n K Q Y ∧
      u=((K:ℤ)-N,(Q:ℤ)-P) := by
  obtain ⟨i,h⟩ := copias p s
  obtain ⟨j,g⟩ := copias q t
  let P := i+j+(-u.2).toNat
  let Q := i+j+u.2.toNat
  obtain ⟨k,h₁⟩ := h P (by unfold P;omega)
  obtain ⟨l,g₁⟩ := g Q (by unfold Q;omega)
  let N := k+l+(-u.1).toNat
  let K := k+l+u.1.toNat
  obtain ⟨X,r⟩ := h₁ N (by unfold N;omega)
  obtain ⟨Y,f⟩ := g₁ K (by unfold K;omega)
  refine ⟨N,K,P,Q,X,Y,r,f,?_⟩
  ext <;> simp only
  · unfold K N;omega
  · unfold P Q;omega

theorem traslada (r : Envio a m N P X) (f : Envio b n K Q Y)
    (p : viajero w) (q : viajero v) (u : Coordenadas) :
    pista (X w) (Y v) u ↔ pista w v (u+((K:ℤ)-N,(Q:ℤ)-P)) := by
  obtain ⟨_,_,g,h⟩ := r.1 w p
  obtain ⟨_,_,k,l⟩ := f.1 v q
  rw [CodexBCuartoPiso.cola (CodexBCuartoPiso.uno p) (CodexBCuartoPiso.uno q)]
  constructor
  · rintro ⟨i,j,d⟩
    obtain ⟨x,y⟩ := estira d (N+K)
    have e : iterar (N+(i+K)) (X w) = iterar (K+(j+N)) (Y v) := by
      rw [show N+(i+K) = i+(N+K) by omega,show K+(j+N)=j+(N+K) by omega,x]
    rw [sumar N _ (X w),sumar K _ (Y v),g,k] at e
    rw [show i+(N+K)=N+(i+K) by omega,show j+(N+K)=K+(j+N) by omega,
        suma _ N,suma _ K,g,k] at y
    refine ⟨_,_,e,?_⟩
    rw [←y]
    ext <;> simp [marca,h,l] <;> omega
  rintro ⟨i,j,d,e⟩
  refine ⟨N+i,K+j,by rw [sumar,sumar,g,k,d],?_⟩
  rw [suma,suma,g,k]
  have y := congrArg Prod.fst e
  have z := congrArg Prod.snd e
  ext <;> simp [marca,h,l] at y z ⊢ <;> omega

theorem lectura (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n) (u : Coordenadas) :
    ∃ N K P Q X Y, Envio a m N P X ∧ Envio b n K Q Y ∧
      ∀ w v, viajero w → viajero v →
        (mapa (ventana 45) w v u ↔ mismaFila (X w) (Y v)) := by
  obtain ⟨N,K,P,Q,X,Y,r,f,g⟩ := ajusta p q s t u
  refine ⟨_,_,_,_,_,_,r,f,?_⟩
  intro w v l k
  rw [CodexBCoordenadasEn45.completa l k le_rfl,
      CodexBIgualdadDeFilas.exacta (r.1 w l).2.1 (f.1 v k).2.1,
      ←CodexBIgualdadDeFilas.cero,traslada r f l k,zero_add,←g]

theorem todas (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n)
    (l : viajero w) (u : Coordenadas) :
    ∃ x∈sub a m, ∃ y∈sub b n, viajero x ∧ viajero y ∧ Identicos x w ∧ Identicos y w ∧
      ∀ z, mapa (ventana 45) x y z ↔ mapa (ventana 45) w w (z-u) := by
  obtain ⟨N,K,P,Q,X,Y,r,f,g⟩ := ajusta p q s t (-u)
  obtain ⟨h,v₁,e,_⟩ := r.1 w l
  obtain ⟨j,v₂,d,_⟩ := f.1 w l
  refine ⟨_,h,_,j,v₁,v₂,CodexBFilasDiferentes.mismaCola e,
    CodexBFilasDiferentes.mismaCola d,?_⟩
  intro z
  rw [CodexBCoordenadasEn45.completa v₁ v₂ le_rfl,
    CodexBCoordenadasEn45.completa l l le_rfl,traslada r f l l,←g,sub_eq_add_neg]

end CodexBLecturaEnDosProgresiones
#print axioms CodexBLecturaEnDosProgresiones.ajusta
#print axioms CodexBLecturaEnDosProgresiones.traslada
#print axioms CodexBLecturaEnDosProgresiones.lectura
#print axioms CodexBLecturaEnDosProgresiones.todas
