import CodexBCimaProyectada

/- Codex B · Todos los récords pares de la pendiente del permanente
   aparecen como cimas en su propia órbita de la regla de centros. -/
namespace CodexBMarcasPrecio
open Filter Salidas Reinicios CodexBEntorno CodexBCima CodexBEntornoZona CodexBRecorrido
open CodexBFila CodexBProyectar CodexBArbolCima CodexBPrimerExceso CodexBRecordPrecio
open CodexBProgresionCopia CodexBLimiteL CodexBBaseLocal CodexBPermanentePrecio
variable {x y b X Y p H j : ℕ}

theorem manda (h : Activo b x) (g : Zona b x) : Lider b (b+1) x := by
  obtain ⟨s,r⟩ := h
  exact unico r.2.2.1 g ▸ r

theorem marca (q : Permanente x) (r : Cima x j) :
    ∃ y, Admite y ∧ cima y=iterar j x ∧ ∃ i, limite^[i] x=y := by
  have p := CodexBPermanentePrecio.admite q
  obtain ⟨H,o,w⟩ := llegada q.1 j
  obtain ⟨t,g,s,a,f,m,c,z⟩ := elige (CodexBPeriodoLocal.suave j H)
    ((CodexBEntornoZona.adm p).and ((par r).and
      ((grande q (2^j) (by positivity)).and (w.and (alto (3^(H+H)))))))
  let X := x+Modulo j H*t
  have px : 0<X := by have := a.1;unfold X;omega
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (BasesPadres.positivo j X px).ne'
  have u := llega px f.1 e
  have l : X≤b := u.2 0 f.1.1
  let A := aumento j j x*t
  have h := (menos o (c _ e) u).le
  have w : X=x+CodexBTraslado.paso H j x*A := by
    unfold X A
    rw [←mul_assoc,origen le_rfl h]
  have d : Datos b (iterar j x) H A := by
    refine ⟨BasesPadres.positivo _ _ q.1,o,by unfold X at l;omega,c _ e,
      ((dos _).prod (tres _)).prod g,dvd_mul_of_dvd_right s _,?_⟩
    exact e.symm.trans (by rw [w,(CodexBTraslado.sube h _ _).1])
  have k := posicion d u rfl w
  have t' := CodexBReservaCaja.cota X j
  rw [e] at t'
  change Activo (2^j*X) X at m
  have v := manda (activo m l (by omega)) k.zona
  have paridad : (b+1)%2=0 := by rw [←u.1];exact f.2
  exact CodexBCimaProyectada.hasta_pie d k v paridad

end CodexBMarcasPrecio

#print axioms CodexBMarcasPrecio.marca
