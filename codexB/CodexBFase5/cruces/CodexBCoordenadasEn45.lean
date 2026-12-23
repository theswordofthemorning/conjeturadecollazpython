import CodexBCartografia

/- Codex B · Una cadena de la red de 45 reproduce el desplazamiento
   exacto de cualquier encuentro, en capas e impares simultáneamente.
   También vale con las fechas recortadas de las 37 tarjetas. -/
namespace CodexBCoordenadasEn45
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUmbralDeVentanas (despues)
open CodexBRedConRelevos (Regla releva)
open CodexBRedReducida45 (conecta agrega)
open CodexBBastanDieciocho (fina relevos incluye red)
open CodexBCartografia
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j w m n D : ℕ} {u v : Coordenadas} {L : Regla}

theorem sigue (g : releva L) (p : viajero x) (f : L x 1) (m : ℕ) :
    ∃ w i, viajero w ∧ L w i ∧ iterar (m+1) x=iterar i w ∧
      Ruta L x w m (marca x (m+1)-marca w i) := by
  induction m with
  | zero =>
    exact ⟨x,1,p,f,rfl,by rw [sub_self];exact .cero _⟩
  | succ m ih =>
    obtain ⟨a,i,h,q,e,r⟩ := ih
    obtain ⟨b,t,j,l,k,s⟩ := g _ (despues p (by omega : 0<m+1))
    have c := e.symm.trans s.symm
    have d : enlace L a b (marca a i-marca b j) := ⟨h,t,i,j,q,l,c,rfl⟩
    have u := pega r (camino d)
    rw [sub_add_sub_cancel] at u
    have v := estira (u:=marca x (m+1)-marca b j)
      (show anota x (m+1) b j (marca x (m+1)-marca b j) from ⟨s.symm,rfl⟩) 1
    exact ⟨b,j+1,t,k,v.1,by rw [v.2];exact u⟩

theorem cierra (g : releva L) (p : viajero x) (q : viajero y)
    (a : L x 1) (b : L y 1) (e : anota x i y j u) :
    Ruta L x y (i+1+j) u := by
  obtain ⟨w,k,h,c,s,r⟩ := sigue g p a i
  obtain ⟨z,l,t,d,f,v⟩ := sigue g q b j
  have m := estira e 1
  have n : enlace L w z (marca w k-marca z l) :=
    ⟨h,t,k,l,c,d,s.symm.trans (m.1.trans f),rfl⟩
  have w := pega (pega r (camino n)) (revierte v)
  rwa [neg_sub,sub_add_sub_cancel,sub_add_sub_cancel,m.2] at w

theorem exacta (g : releva L) (p : viajero x) (q : viajero y)
    (a : L x 1) (b : L y 1) : mapa L x y u ↔ pista x y u := by
  constructor
  · exact fun ⟨_,r⟩=>realiza r
  rintro ⟨i,j,e⟩
  exact ⟨_,cierra g p q a b e⟩

theorem fina_exacta (p : viajero x) (q : viajero y) :
    mapa (conecta fina) x y u ↔ pista x y u :=
  exacta (agrega relevos) p q (.inl rfl) (.inl rfl)

theorem cabe (w i : ℕ) (p : red w i) : ventana 45 w i := by
  unfold ventana
  rcases p with t|⟨t,_⟩ <;> omega

theorem dieciocho (p : viajero x) (q : viajero y) :
    mapa red x y u ↔ pista x y u := by
  refine ⟨fun ⟨_,r⟩=>realiza r,fun e=>?_⟩
  obtain ⟨m,h⟩ := (fina_exacta p q).mpr e
  exact ⟨_,relaja incluye h⟩

theorem completa (p : viajero x) (q : viajero y) (h : 45≤D) :
    mapa (ventana D) x y u ↔ pista x y u := by
  refine ⟨fun ⟨_,r⟩=>realiza r,fun e=>?_⟩
  obtain ⟨m,a⟩ := (dieciocho p q).mpr e
  exact ⟨_,relaja (fun w i b=>(show i≤45 from cabe w i b).trans h) a⟩

theorem registra (p : viajero x) (q : viajero y) (e : iterar i x=iterar j y) :
    Ruta (ventana 45) x y (i+1+j) (marca x i-marca y j) := by
  have t : anota x i y j (marca x i-marca y j) := ⟨e,rfl⟩
  exact relaja cabe (relaja incluye (cierra (agrega relevos) p q (.inl rfl) (.inl rfl) t))

end CodexBCoordenadasEn45
#print axioms CodexBCoordenadasEn45.fina_exacta
#print axioms CodexBCoordenadasEn45.dieciocho
#print axioms CodexBCoordenadasEn45.completa
#print axioms CodexBCoordenadasEn45.registra
