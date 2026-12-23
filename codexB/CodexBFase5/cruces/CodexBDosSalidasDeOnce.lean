import CodexBSeparaLosTrece

/- Codex B · Dos residuos binarios para cualquier emisor de peso
   once. El resto de una salida de 28, en cambio, es siempre 31
   módulo 32 después del paso 16. -/
namespace CodexBDosSalidasDeOnce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBTextoDeUves CodexBSeparaLosTrece
open CodexBPadresDelCruce CodexBAjusteEnlace CodexBDosExcepciones
open CodexBCuatroDescartes CodexBSubfamiliasDelCruce CodexBNudoCorto
open CodexBCorteCatorce (Envia tritos)
open CodexBNudoDeV (En dentro)
open CodexBCuentaCatorce (emite)
variable {r s t u x y z i j k a : ℕ}

set_option maxHeartbeats 155000000 in
set_option maxRecDepth 64000 in
theorem ejemplos :
    (Pareja 3375 529435 ∧ Pareja 11007 70683) ∧
    (Pareja 11935 93951 ∧ Pareja 16111 332827) ∧
    (Pareja 5223 97383 ∧ Pareja 5403 463899) ∧
    (Pareja 6811 490599 ∧ Pareja 18079 463899) := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem destinos (v : CodexBDoceIntermedios.fila i) :
    ∃ t u, t%9=i ∧ u%9=i ∧ Admite t ∧ Admite u ∧ t%128≠u%128 := by
  obtain ⟨⟨g,h⟩,⟨b,c⟩,⟨l,m⟩,⟨d,e⟩⟩ := ejemplos
  rcases v with rfl|rfl|rfl|rfl
  · exact ⟨3375,11007,rfl,rfl,⟨_,g⟩,⟨_,h⟩,by decide⟩
  · exact ⟨11935,16111,rfl,rfl,⟨_,b⟩,⟨_,c⟩,by decide⟩
  · exact ⟨5223,5403,rfl,rfl,⟨_,l⟩,⟨_,m⟩,by decide⟩
  exact ⟨6811,18079,rfl,rfl,⟨_,d⟩,⟨_,e⟩,by decide⟩

theorem fila (p : Padre r) (e : Envia r (t%9)) (q : Padre t) :
    Filas r 3375 (.una r t::final t 3375) := by
  rw [Filas,largo,paso,mul_add,CodexBFilasDeLectura.total,CodexBFilasDeLectura.precio,mul_one]
  exact compone (CodexBCorteCatorce.correcta p q e).enlace (tres q padres.2.1 rfl)
    (fun _ _ _ a b=>⟨_,a,b⟩)

theorem abierta (p : Padre r) (l : peso 16 r=11) (e : Envia r (t%9)) (v : Admite t) :
    ∃ i, Abierto (P r i) ∧ 4*iterar 16 (P r i)%128=(9*t+5)%128 := by
  obtain ⟨j,f⟩ := v
  obtain ⟨x,z,g,h⟩ := CodexBTrasladoDeFilas.origen p (fila p e f.1)
  obtain ⟨w,c,k⟩ : ∃ w, Cita r t 14 x w ∧ lee (final t 3375) w z := h
  obtain ⟨b,d,u⟩ := separa k
  have a : Camino x := by
    refine ⟨w,[.una r t],(simple _ _ _).mpr c,by change 1≤4;decide,?_,t,b,3375,z,⟨_,f⟩,d,u⟩
    have h0 := CodexBCorteCatorce.peso_final e
    simp only [CodexBPrefijoDeOnce.Debil,CodexBFilasDeLectura.total,
      CodexBFilasDeLectura.precio,CodexBCorteCatorce.tritos,largo,paso];omega
  have i := CodexBTransportaCatorce.dos c.2.2 (CodexBNudoDeV.cuatro c.2.1)
  refine ⟨x/589824,?_⟩
  rw [←CodexBNudoDeV.origen c.1]
  exact ⟨⟨CodexBExtremosDeRama.inicial g,aplica (.inr (.inr (.inl a)))⟩,
    by rw [i];have := c.2.1.2;omega⟩

theorem dos (p : Padre r) (l : peso 16 r=11) (e : emite r) :
    ∃ i j, Abierto (P r i) ∧ Abierto (P r j) ∧
      iterar 16 (P r i)%32≠iterar 16 (P r j)%32 := by
  obtain ⟨a,b,c⟩ := CodexBCuentaCatorce.clase.mp e
  obtain ⟨t,u,f,g,h,k,q⟩ := destinos b
  obtain ⟨i,m,n⟩ := abierta p l (by rwa [f]) h
  obtain ⟨j,d,v⟩ := abierta p l (by rwa [g]) k
  refine ⟨i,j,m,d,fun w=>q ?_⟩
  have r0 : iterar 16 (P r i) ≡ iterar 16 (P r j) [MOD 32] := w
  have r1 : 9*t+5 ≡ 9*u+5 [MOD 128] := Eq.trans n.symm (Eq.trans (r0.mul_left' 4) v)
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 128 9=1) (r1.add_right_cancel' 5)

theorem puerta (g : Nudo r s x y) : iterar 16 x%32=31 := by
  obtain ⟨j,h⟩ := g.2.2.1
  rw [h,CodexBCincoPuertas.puerta];split_ifs <;> omega

end CodexBDosSalidasDeOnce
#print axioms CodexBDosSalidasDeOnce.ejemplos
#print axioms CodexBDosSalidasDeOnce.abierta
#print axioms CodexBDosSalidasDeOnce.dos
#print axioms CodexBDosSalidasDeOnce.puerta
