import CodexBAjustaLaUltimaUve

/- Codex B · Todo texto finito de paridades se puede escribir en
   medio de un viaje entre dos etiquetas prefijadas. El precio
   adicional es constante, independiente del texto y sus extremos. -/
namespace CodexBCualquierCentro
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (M eleva escala mantiene salida uve etiqueta)
open CodexBRelojDeMarcas (reloj)
open CodexBSeccionDeLaRed (ultimo)
open CodexBTramosDeUves (total)
open CodexBUnTextoLibre (Texto conserva cruza)
open CodexBAjustaLaUltimaUve (salida_fija reconoce)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {w v a n i : ℕ}
set_option maxHeartbeats 1450000

theorem ajusta (x k a n y b : ℕ) :
    ∃ t r s, x+3^k*t=a+2^n*r ∧ iterar n (x+3^k*t)=y+2^b*s := by
  obtain ⟨j,l,u⟩ := cruza (iterar n a) (peso n a) y b
  obtain ⟨t,m,e⟩ := cruza x k (a+2^n*j) (n+b)
  have h : x+3^k*t=a+2^n*(j+2^b*m) := by rw [e,pow_add];ring
  refine ⟨t,_,l+3^peso n a*m,h,?_⟩
  rw [h,(alzar _ _ _).1,mul_add,←add_assoc,u]
  ring

theorem abre (w a n y b : ℕ) :
    ∃ t r s, iterar 16 (punta w+M*t)=a+2^n*r ∧
    peso 16 (punta w+M*t)=peso 16 (punta w) ∧
    iterar n (iterar 16 (punta w+M*t))=y+2^b*s := by
  obtain ⟨t,r,s,e,g⟩ := ajusta (iterar 16 (punta w)) (peso 16 (punta w)+47) a n y b
  refine ⟨t,r,s,?_⟩
  rw [show M=2^16*3^47 by unfold M;decide,mul_assoc,(alzar _ _ _).1,(alzar _ _ _).2,
    ←mul_assoc (3^peso 16 (punta w)),←pow_add]
  exact ⟨e,rfl,g⟩

theorem entre (p : viajero w) (q : viajero v) (n a : ℕ) :
    ∃ x d, viajero x ∧ uve x=uve w ∧ uve (sigue^[d] x)=uve v ∧
      reloj x d=16+n+189 ∧ total x d=peso 16 (punta w)+peso n a+47 ∧
      Texto n (iterar 16 (punta x)) (fun i=>iterar i a%2) := by
  obtain ⟨y,u⟩ := salida_fija q
  obtain ⟨t,r,s,e,h,g⟩ := abre w a n y (188+17)
  let x := eleva w t
  have b : punta x=punta w+M*t := (salida p t).1
  have j : iterar (16+n+188) (punta x)=ultimo (eleva v s) := by
    rw [b,sumar,sumar,g,(u s).1]
  obtain ⟨d,k,m⟩ := reconoce (mantiene p t) (mantiene q s) j
  refine ⟨x,d,mantiene p t,etiqueta p t,?_,m,?_,?_⟩
  · rw [show sigue^[d] x=eleva v s from k];exact etiqueta q _
  · change peso (reloj (eleva w t) d) (punta x)=_
    rw [m,show 16+n+188+1=16+n+(188+1) by omega,b,Cota.sumaPeso,sumar,g,(u s).2,
      Cota.sumaPeso,h,e,(alzar _ _ _).2]
  rw [b,e]
  exact conserva a n r

theorem libre (p : viajero w) (q : viajero v) (n : ℕ) (f : ℕ → ℕ) (h : ∀ i<n, f i≤1) :
    ∃ x d, viajero x ∧ uve x=uve w ∧ uve (sigue^[d] x)=uve v ∧
      reloj x d=16+n+189 ∧ Texto n (iterar 16 (punta x)) f := by
  obtain ⟨a,u⟩ := CodexBUnTextoLibre.existe n f h
  obtain ⟨x,d,t,b,c,g,_,e⟩ := entre p q n a
  exact ⟨x,d,t,b,c,g,fun i l=>(e _ l).trans (u _ l)⟩

end CodexBCualquierCentro
#print axioms CodexBCualquierCentro.ajusta
#print axioms CodexBCualquierCentro.abre
#print axioms CodexBCualquierCentro.entre
#print axioms CodexBCualquierCentro.libre
